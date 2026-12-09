# Sketch syntax

This is the notation used to write example scripts while the design is being
worked out. No parser exists. It is stable enough to compare sketches and no
more; anything here can change when a sketch shows it reads badly.

The base is the syntax of [Funcy v0.4.1](https://github.com/Abastro/Funcy/tree/v0.4.1).
The design it carries is in [design-notes.md](design-notes.md).

## Taken from Funcy

**Declarations.** A name, its type, and either an expression or equations.
Layout is by indentation. Comments are `//` and `/* */`.

```
not : Bool -> Bool = \case
  False -> True
  True -> False

(|>) : (a, a -> b) -> b where
  x |> f = f x
```

**Grouped parameters.** A function takes one argument. Operands go in a
tuple, named options go in a record. Currying is used for "options first,
subject last", so that functions chain with `|>`, `<|`, `>>` and `<<`.

```
(+) : (a, a) -> a
option : { decon: a -> t, default: t } -> (Option a -> t)

names |> List.filterMap parseName |> List.sortDescBy (.date)
```

**Lambdas and matching.** `\x -> e` and `\case`, with record punning:
`{decon, default}` binds or passes fields by name, and `{srcMap, tarMap = id}`
mixes punned and explicit fields.

**Tagged arrows and blocks.** `a -[T]> b` is an arrow in `T`, and `{T| ... }`
is a block in `T`. Inside a block, `in p` binds the block's argument, `x := e`
runs `e` and binds its result, and `out e` gives the block's result. Rebinding
a name with `:=` shadows it.

**Tagged brackets.** `[tag| ... |]` marks something the language does not
define by ordinary means, as `[basis| Arith.I8 |]` does for primitives.

**Data.** `construct` declares data by its constructors, `destruct` declares
codata by its observations, `class` and `instance` as in Haskell, `var (a, b)`
declares implicit variables for the declarations that follow, `#[...]`
attaches attributes, and `module`, `import`, `include` and `hide` control
names.

## Added for this design

**Phase tags.** The tagged arrow and block carry the fragments.

| Tag | May abort | May act on the world | May hold handles |
|---|---|---|---|
| none (`->`) | no | no | no |
| `Parse` | yes | reads only | no |
| `Act` | no | yes | yes |
| `Script` | a sequence of `Parse` and `Act` blocks | | |

A plain `->` is the total fragment. Types may mention only total terms; a
block contributes to a later type through the names it binds.

**Evidence fields.** A record type may be dependent: a later field's type can
mention earlier fields. A field marked `proof` is erased at runtime.

```
Request : Type = {
  keep: Nat,
  proof keepPos: keep >= 1
}
```

Because parameters are grouped in records, a function that needs evidence
takes it as a field, and punning passes it along.

**Refutable binding.** `pattern := e else handler` binds when the result of
`e` matches. Otherwise it applies `handler` to the value that did not match,
and the handler must leave the block. This is how the outcome of an operation
on the world is handled without nesting.

```
Ok dir := Dir.open path  else (CannotOpen >> fail)
```

**Handles.** A handle type is declared with `resource` and names its abandon
action, which consumes the handle and reports a failure as a value.

```
resource Staged
  abandon = Stage.discard     // Staged -[Act]> Option AbandonFailure
```

A handle bound inside an `Act` block belongs to that block. An operation
either borrows a handle, written `borrow T` in its signature, and leaves it
held, or consumes it. A consuming operation that fails either returns the
handle inside its error or has consumed it anyway; it never leaves this open.

```
Dir.list      : borrow Dir -[Act]> Result (ListError, List Name)
Dir.close     : Dir -[Act]> Result (CloseError, ())
Stage.publish : { dir: borrow Dir, staged: Staged, ... }
                  -[Act]> Result ((PublishError, Staged), ())
```

**Leaving an `Act` block.** There are two ways out, and the block's value is
an `Outcome (f, a)`.

- `out e` gives `Done e`. A handle that appears in `e` moves to the caller.
  It is a type error if any other handle belonging to the block is still
  held, so nothing is released behind the author's back on the success path.
- `fail e` gives `Failed { cause = e, abandoned = fs }`. A handle that appears
  in `e` moves to the caller, which is how a failed operation gives its
  argument back. It runs the abandon action of every other handle the block
  holds, most recently acquired first,
  attempts all of them, and collects their failures in `fs`.

`fail` may appear only directly in the block or in an `else` handler of the
block, not inside a function passed elsewhere, so its target is always the
enclosing block. A handle that comes back inside an error keeps the place in
the order that it had when first acquired.

A function whose body is an `Act` block follows the same rules. A handle
passed to it by value belongs to its block from then on. Only the caller's
most recently acquired handles may be passed by value: otherwise the callee
could abandon a handle older than ones the caller still holds, and abandon
order would no longer be newest first across the two. Any handle may be
passed as a borrow.

**Discharge brackets.** An obligation that is not proved is filled by one of
three tagged brackets. These are the only forms that add to the ledger.

```
portOk = [assumed| "ports come from the registry" |]
sorted = [tested| cases = 1000 |]
bound  = [solved| |]
```

**Policy.** A line in the module header states which ledger entries the
module's definitions may reach.

```
policy assumed only Command
```

**Command declarations.** A `command` block declares an external program's
interface. Each entry is a function from a record of flags to a `Command t`,
a total value describing an invocation whose output parses as `t`. Running it
is an `Act`. The declaration is an assumed ledger entry of kind `Command`.

```
command Tar = "tar"
  version "GNU tar 1.35"
  source "written by hand from the manual"

  create : { source: Path, compress: Compress, to: Stdout } -> Command Bytes
  exits { 0 = Done, 1 = FilesChanged, 2 = Fatal }
```

## Not yet decided

- How one handle's dependence on another is stated, for example a staged
  file on its directory, so that closing the directory first is an error.
- Whether a block may opt in to releasing some handles automatically at `out`.
- How signals are delivered while a handle is held.
- Whether evidence fields can be found automatically when omitted.
- The syntax of policies beyond the single form above.
- How a declaration states an output type that depends on its flags, beyond
  listing one entry per supported combination.
- Whether command entries state what they read and write, and whether a
  block can be marked `rerunnable`. Both are proposed in
  [rerun-safety.md](rerun-safety.md).
