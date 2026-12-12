# Isolated working-state checkpoint experiment

`collatz_research.working_state` stores a deliberately bounded typed snapshot in a
caller-selected SQLite database. Checkpoints atomically compare the checkpoint
counter, replace the snapshot, and increment the counter; stale writers fail.
Close and reopen the same database to recover the last committed snapshot.
Use a new, dedicated file, never the OpenClaw database or a copy of it.

This is not the formal-math runtime, a full schema, a dispatch log, a recovery
manifest, a workflow controller, or a migration. Hypothesis and validation are
opaque text, not the skill's structured sub-schemas. No derived history,
transition validation, automatic checkpointing, or live integration is provided.
The workflow availability gate remains fail-closed. SQLite durability depends on
the filesystem and SQLite configuration; this is not a backup mechanism.

The store initializes only a newly created file and rejects existing unmarked
databases and hardlinked files. Existing unmarked experimental stores require
manual export to a new store; they are not migrated. Store paths and their
parent directories must not be modified concurrently by untrusted processes.
