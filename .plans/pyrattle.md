# Project: PyRattle — Python frontend for AnTT

## Objective

Build a small, statically analyzed subset of Python that supports formal verification using the AnTT proof assistant from Anthropic's Rattle project.

The goal is to reuse AnTT's existing dependent type theory, elaborator and proof-checking kernel, without implementing a new proof assistant or depending on Rattle's Rust-like source language.

PyRattle should be an independent Python frontend that translates typed Python functions and their contracts into proof obligations consumable by AnTT.

Repository: https://github.com/anthropics/rattle

Relevant directories:
- `antt/`: AnTT proof assistant and kernel.
- `rattle/`: Rattle compiler, program logic and examples.

## 1. Language design

The source language should be valid Python syntax, using ordinary Python type annotations and a small set of PyRattle decorators.

Example:

```python
import pyrattle as pr

@pr.contract(
    requires=pr.amount > 0 and pr.account.balance >= pr.amount,
    ensures=pr.result >= 0,
)
def withdraw(
    account: Account,
    amount: int,
) -> int:
    account.balance -= amount
    return account.balance
```

Contracts are declarative expressions, not executable Python functions.

### Important: AST-based interpretation

Do NOT evaluate contract expressions.

Parse source files using Python's `ast` module and interpret contract expressions directly from their AST nodes.

This is intentional.

For example:

```python
pr.amount > 0 and pr.account.balance >= pr.amount
```

Should be interpreted as a logical conjunction, regardless of Python's inability to overload `and`.

Do not rewrite `and` to `&`, require lambdas, or use strings.

The AST is the source of truth for contract expressions.

The `pr` namespace is a syntactic namespace used to identify symbolic references. Its attributes represent function parameters, return values and special logical constructs.

Important runtime consideration: Python normally evaluates decorator arguments during module import. Therefore, the static checker must never import or execute the source module to extract contracts. Decide separately whether harmless runtime importability is desirable; do not compromise the AST-based design to achieve it.

## 2. Initial supported language subset

Keep the first version deliberately small.

### Python types

Initially support:

- `int`
- `bool`
- Function parameters with explicit type annotations.
- Explicit return type annotations.

Consider adding `float`, tuples, lists and dataclasses later.

Reject unsupported types explicitly.

### Contract expressions

Initially support these AST nodes:

- `Name`
- `Attribute`
- `Constant`
- `Compare`
- `BoolOp` (`and`, `or`)
- `UnaryOp` (`not`, unary minus)
- `BinOp` (basic arithmetic)
- `Call` (only explicitly supported PyRattle constructs)

Reject unsupported expressions with useful source locations and error messages.

### Special symbols

Define a clear representation for:

- `pr.result`: function return value.
- `pr.old(expression)`: value before function execution.
- `pr.all(...)`: logical conjunction.
- `pr.any(...)`: logical disjunction.

Keep the namespace extensible for future constructs such as quantifiers and loop invariants.

## 3. Architecture

Separate the implementation into independent layers.

### A. Python frontend

Responsibilities:

- Parse source files.
- Find decorated functions.
- Extract function signatures and type annotations.
- Extract contracts from decorator AST nodes.
- Validate the supported Python subset.
- Preserve source locations for diagnostics.

Never execute the analyzed module.

### B. Verification IR

Design an explicit intermediate representation independent of both Python AST and AnTT.

It should represent:

- Primitive types.
- Variables and parameters.
- Constants.
- Arithmetic expressions.
- Comparisons.
- Logical expressions.
- Attribute access.
- Function return values.
- Old-state references.
- Preconditions and postconditions.
- Function bodies and control flow, as supported.

Do not make the IR a thin wrapper around Python AST nodes.

### C. AnTT backend

Translate the Verification IR into the actual input representation supported by AnTT.

This is a central project requirement.

Investigate whether the most appropriate integration is:

1. Generate `.antt` source files.
2. Use AnTT's Rust library and its parser/elaborator APIs.
3. Construct elaborated terms directly through its public interfaces.
4. Generate proof obligations in the same format or structure used by Rattle.

Do not assume these approaches are interchangeable.

Prefer the simplest supported integration that can be tested end-to-end.

## 4. Critical research task: understand Rattle's verification pipeline

Before implementing the backend, inspect the actual Rattle and AnTT source code.

Understand:

- How Rattle represents function contracts.
- How contracts are translated into proof obligations.
- What role MIR plays.
- Which definitions and modules encode function specifications.
- How proof obligations are represented in AnTT.
- How generated goals are exposed to the proof checker.
- Which AnTT APIs are public and usable independently of Rattle.

Read relevant source files, tests and examples rather than relying only on README descriptions.

In particular, determine whether we can reuse Rattle's program logic independently of its frontend, or whether we need to implement a small Python-specific program logic.

Document the findings before committing to an architecture.

## 5. First vertical slice

The MVP should demonstrate a complete pipeline for a simple pure function.

Example:

```python
import pyrattle as pr

@pr.contract(
    requires=pr.x >= 0,
    ensures=pr.result >= pr.x,
)
def increment(x: int) -> int:
    return x + 1
```

The checker should:

1. Parse the Python file.
2. Extract the signature and contracts.
3. Analyze the function body.
4. Construct a semantic representation of the function.
5. Generate a proof obligation.
6. Translate the obligation to AnTT.
7. Invoke AnTT to check the generated declaration or proof.

The example should produce a meaningful verification result, not merely generate an AnTT file containing the original contract.

Add a negative example where the postcondition is false and demonstrate that verification fails.

## 6. Important semantic considerations

Do not assume that verifying a contract is equivalent to checking its syntax.

The backend must account for the relationship between the function body and its specification.

For the initial subset, prioritize pure functions with:

- Integer arithmetic.
- Boolean conditions.
- Conditional returns.
- Simple recursion, if feasible.

Do not attempt to model all Python semantics.

Defer:

- Arbitrary mutation and aliasing.
- Reflection and monkey patching.
- Dynamic dispatch.
- Async and generators.
- Arbitrary external calls.
- Unrestricted object behavior.

Reject unsupported constructs instead of silently making assumptions.

## 7. Development principles

- Python is the source language.
- AnTT is the proof assistant and trusted checking kernel.
- PyRattle is an independent frontend, not a fork of Rattle.
- Keep the verification IR independent of AnTT implementation details.
- Do not duplicate AnTT's type theory or proof kernel.
- Keep the initial implementation small and testable.
- Prefer explicit unsupported-feature errors over incomplete verification.

## 8. Deliverables

First, produce a short architecture/research report containing:

1. AnTT's actual integration interfaces.
2. Rattle's contract-to-proof-obligation pipeline.
3. Recommended PyRattle architecture.
4. The smallest feasible end-to-end implementation.
5. Known limitations and unresolved questions.

Then implement the first vertical slice.

Include:

- A working CLI.
- A small Python API.
- An AST-based parser.
- Verification IR.
- AnTT backend.
- Positive and negative tests.
- A README explaining the syntax and limitations.

The main success criterion is an actual Python function whose contract is translated into an AnTT proof obligation and checked by AnTT.
