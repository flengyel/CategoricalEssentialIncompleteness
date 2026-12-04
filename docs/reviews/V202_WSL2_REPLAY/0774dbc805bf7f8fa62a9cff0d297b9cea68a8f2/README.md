# Serial WSL2 replay of CEI v202

The native verifier exited 0 at `0774dbc805bf7f8fa62a9cff0d297b9cea68a8f2` and recorded success on all 2,644 commands. The run started at 2026-12-03T23:53:32.210627+00:00 and finished its six follow-up checks at 2026-12-04T09:49:44.604402+00:00. [Tested correspondence](https://github.com/flengyel/CategoricalEssentialIncompleteness/blob/0774dbc805bf7f8fa62a9cff0d297b9cea68a8f2/FORMALIZATION_STATUS_V202.md) · [Native receipt](verification.json.gz) · [Command logs](commands.tar.gz)

## Inputs and kernel evidence

The run used Lean (version 4.35.0-rc2, x86_64-unknown-linux-gnu, commit 11acb17ec6b07a8f9e9173e6845197929540936b, Release). All 16 package checkouts matched their pins and were clean at the beginning and end of native verification. The verification input hashes agree with 3,289 Git blobs at the tested commit. [Dependency revisions](https://github.com/flengyel/CategoricalEssentialIncompleteness/blob/0774dbc805bf7f8fa62a9cff0d297b9cea68a8f2/Lean/lake-manifest.json) · [Input reconciliation](replay.json)

The verifier checked 2,636 edition modules with warnings treated as errors. Its transitive axiom audit records 1,274 retained declarations and 49,188 current declarations. The recorded axiom union is `Classical.choice`, `Quot.sound`, `propext`. The final focused command replayed `CategoricalEssentialIncompleteness.V46ForkEndpointStrictness` with Lean’s kernel checker. [Complete command records](commands.tar.gz)

| File or input set | SHA-256 |
| --- | --- |
| Decompressed native receipt | `898888c77de5ba0e0a68b0f1ab320135f01f69bb475d3c94687f8e5a6dfaf4f7` |
| Command archive | `a9bf482d16a8d347e06aa714cd79428d98564b297a951944c731f161159e1e85` |
| Native input snapshot | `3d64bb339fb632522ce82d4706421cb4cb99e54d22e8f45bd586880ef81964af` |
| Selected correspondence | `de85536a11ea14ab233ac5aa9ad0f8918b5c7804e597e19ff8f962d829aee969` |
| Manuscript PDF | `de45325bf4a333ff6d0e05e01a4913cf4018076f2eabeb61695cce2ed3f4ba0a` |
| Manuscript source archive | `8843ec695144266f547b22ec96fa68c91d1a1d6c0a5df61d7a663b4212a35514` |

## Guard and follow-up commands

The probe recorded a memory limit of 5,999,996,928 bytes, a swap limit of 0 bytes, `LEAN_NUM_THREADS=1` and 0 OOM kills. The table lists kernel readings in bytes. A dash indicates that the command ran outside the guard or the specified counter was not recorded. [Resource observations and command lines](replay.json)

| Command | Exit | Memory peak | Swap peak | OOM | OOM kills |
| --- | ---: | ---: | ---: | ---: | ---: |
| Full edition verifier | 0 | 5005385728 | 0 | 0 | 0 |
| Axiom parser tests | 0 | — | — | — | — |
| Manuscript-only verification | 0 | — | — | — | — |
| Palomar target build | 0 | 464101376 | 0 | 0 | 0 |
| Strict challenge check | 0 | 275705856 | 0 | 0 | 0 |
| Strict manuscript checks | 0 | 347111424 | 0 | 0 | 0 |
| Fork endpoint kernel replay | 0 | 1104359424 | 0 | 0 | 0 |

The archive includes the driver’s own command, exit status, toolchain and dependency manifest, the individual native command logs, and the guard and focused logs. [Archive digests](SHA256SUMS)

Both independent source readings at this commit found correspondence gaps in the v202 declarations. [First report](../../V202_WSL2_AUDITS/0774dbc8/reader-one.md) and [second report](../../V202_WSL2_AUDITS/0774dbc8/reader-two.md).
