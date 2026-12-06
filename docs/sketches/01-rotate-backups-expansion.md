# Sketch 1, expanded

The `Act` block of [the backup script](01-rotate-backups.md) rewritten by hand
into a core that has only sequencing, sums, `case`, and linear values. The
core has no `else`, no `fail`, no `out`, no borrowing and no abandon rule.

The purpose is to test one claim from the
[survey on early exit](../research/linear-resources-and-early-exit.md): that
the handle form is surface syntax, and that after expansion a script is an
ordinary linear program with failures as data. If the claim holds, the form
needs no theory of its own beyond the expansion being type-correct.

This was done by hand and has not been checked by a machine.

## The expansion rules used

1. **Borrow.** An operation that borrows a handle takes it and returns it
   beside its result: `r := op h` becomes `(h, r) <- op h`.
2. **Refutable binding.** `p := e else h` becomes a `case` on the result of
   `e`, with the rest of the block as the matching branch and `h` applied to
   the value in the other.
3. **`fail e`.** Becomes one abandon call for each handle the block holds at
   that point, most recently acquired first, followed by
   `return (Failed { cause = e, abandoned = collect [...] })`, where `collect`
   keeps the abandon results that are failures.
4. **`out e`.** Becomes `return (Done e)`. No handle may be held.

## The core program

Each handle is marked where it is consumed. `-- holds:` lists what the block
holds at that point, oldest first.

```
today <- Clock.today
r1 <- Dir.open req.backupDir
case r1 of
  Err e ->                                        -- holds: nothing
    return (Failed { cause = CannotOpen e, abandoned = [] })
  Ok dir ->                                       -- holds: dir
    (dir, r2) <- Dir.list dir
    case r2 of
      Err e ->
        a1 <- Dir.abandon dir                     -- consumes dir
        return (Failed { cause = CannotList e, abandoned = collect [a1] })
      Ok names ->
        let old = doomed { existing = List.filterMap parseName names,
                           keep = req.keep, keepPos = req.keepPos }
        (dir, r3) <- Dir.stage dir
        case r3 of
          Err e ->
            a1 <- Dir.abandon dir                 -- consumes dir
            return (Failed { cause = CannotStage e, abandoned = collect [a1] })
          Ok staged ->                            -- holds: dir, staged
            (staged, r4) <- Stage.fill (staged, Tar.create { ... })
            case r4 of
              Ok Done ->
                (dir, r5) <- Stage.publish { dir, staged, ... }  -- consumes staged
                case r5 of
                  Err (e, staged) ->              -- holds: dir, staged (returned)
                    a1 <- Stage.abandon staged    -- consumes staged
                    a2 <- Dir.abandon dir         -- consumes dir
                    return (Failed { cause = CannotPublish e,
                                     abandoned = collect [a1, a2] })
                  Ok () ->                        -- holds: dir
                    (dir, failures) <- Dir.removeEach (dir, List.map (.text) old)
                    r6 <- Dir.close dir           -- consumes dir
                    case r6 of
                      Err e ->                    -- holds: nothing
                        return (Failed { cause = CannotClose e, abandoned = [] })
                      Ok () ->
                        return (Done failures)
              other ->                            -- holds: dir, staged
                a1 <- Stage.abandon staged        -- consumes staged
                a2 <- Dir.abandon dir             -- consumes dir
                return (Failed { cause = ArchiveFailed other,
                                 abandoned = collect [a1, a2] })
```

## Check

There are seven paths to a `return`. On each one, every handle that was
acquired is consumed exactly once, by `publish`, `close` or an abandon call,
and nothing is consumed twice. So for this script the claim holds: the
expanded program is linear without any rule about exits.

The dependent parts did not take part. `keepPos` is passed through unchanged,
and every `case` is on a value already bound by sequencing. The control
structure of the `Act` block is simply typed, which is what the seam rule in
the design note predicts.

## What writing it out showed

**1. The order of a returned handle had to be decided.** When `publish` fails
it returns `staged` inside the error. Is that handle now the newest, or does
it keep its original place? Here both answers give the same order, because
`staged` was already the newest. They differ once a third handle is acquired
between. The syntax sketch now says a returned handle keeps its original
place, since it is the same resource.

**2. A consuming operation must be definite about failure.** `Dir.close`
consumes `dir` even when it fails, so the `CannotClose` path holds nothing and
abandons nothing. `publish` returns the handle on failure. An operation that
left this unstated could not be expanded. The rule is now in the syntax
sketch.

**3. `fail` needs to see the whole block.** The abandon calls inserted at each
exit depend on what is held there. That is computable only because every
`fail` sits directly in the block. A `fail` inside a function passed to
`List.map` would have no fixed list to abandon, which is why the syntax
sketch forbids it.

**4. The non-matching branch receives a wide value.** `Ok Done := ... else h`
gives `h` everything that is not `Ok Done`: both `Err e` and `Ok FilesChanged`.
The script wraps it whole as `ArchiveFailed`. A real checker would need to
give `h` a type for "the result minus the matched pattern", or simply the
whole result type as here.

**5. Abandoning a directory is closing it and reporting less.** `Dir.abandon`
and `Dir.close` do the same thing to the world. The difference is only that
close failure is the cause on the success path and a side note on the failure
path. This suggests the abandon action of a read-only handle can be derived
from its close operation.

**6. Nothing here covers interruption.** A signal arriving between any two
lines would leave the staged file to the operating system, which is safe
because it is unnamed, and would skip everything else. The expansion has no
place to express that.

## What this does not show

One script is not a proof. The claim to prove is general: for every block
the surface rules accept, the expansion is a well-typed linear program. The
places where a general proof could fail and this script would not notice are
loops that acquire handles, blocks nested in blocks, handles stored inside
data, and the interaction of borrowing with functions passed as arguments.
