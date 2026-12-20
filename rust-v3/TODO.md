# Follow-ups after the API redesign

The crate ships owned, thread-local handles, typed set and map spaces, and
token-backed metadata through `IdMap<V>`. Build schedules with
`Schedule::from_spec` and `ScheduleSpec`, then use `.at(path)` or relative
cursor navigation to inspect and edit the tree.

## Possible future work

- **Parallel algorithms.** Profile solver workloads for independent subproblems.
  Evaluate context-free arithmetic kernels that can run on worker threads.
  Preserve deterministic results, operation accounting and cancellation when
  merging results back on the context thread.
- **Batch schedule edits.** If callers need scripted transformations, define
  whether paths refer to the original tree or the result of each preceding
  edit. Specify how to report conflicting edits and shifted child indices.
- **Command-line tools.** Consider small standalone drivers for scanning,
  scheduling or code generation if users need shell pipelines. Reuse the
  library readers, algorithms and printers.

Historical bring-up records live in [archive](archive/). See the
[quickstart](../QUICKSTART_REF.md) for the current public API.
