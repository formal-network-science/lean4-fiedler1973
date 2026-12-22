# Credits

How this formalization was made.

## Who

- Author and maintainer: The-Anh Vu-Le, who asked for the formalization of the paper.
- Formalization: Claude Code 2.1.354, in the VS Code extension, in one session. The model of the main session
  and of the sub-agents was Claude Opus 5.6 (`claude-opus-5-6`); one sub-agent that read web pages in search
  of a source ran on Claude Haiku 5.5 (`claude-haiku-5-5`).
- Procedure: the [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill, version 4.8.2,
  with the conventions of the collection. The choices that they leave open were made without questions to the
  maintainer: every result that the proofs cite is proved, and each statement that fails as printed is stated in
  the closest correct form.
- Review: no person has reviewed the proofs. Sub-agents other than the writers, all Claude Opus 5.6, checked the
  statements against the scan, compared the proofs with the paper's arguments, and checked
  the report, with its findings and its account of the literature, against the scan and the sources.

## First formalization (2026-12-21 to 2026-12-22)

How it was made:

- The main session read the scan of the paper, which has no TeX source, wrote the inventory of its claims and of
  the results that it cites, and the statements, with the Challenge. A sub-agent compared them with the scan
  while the first proofs were written, and its corrections were applied.
- The main session proved Sections 1 to 3, the bounds 4.1 to 4.3, and the theorems of Courant, Perron and
  Frobenius, and MacDuffee. Two sub-agents worked in parallel: one proved the two bounds of Fiedler (1972), the
  discrete Wirtinger inequalities and the values of `a` for the path and the circuit, the other the
  connectivities of the graphs of the table 4.4 and Whitney's theorem.
- A sub-agent compared every proof with the paper's. Its findings changed the proofs of Section 1, 3.3, 3.7 and
  4.3, to follow the paper more closely.
- The main session ran the audit of the axioms, the route check and Comparator, and wrote the report, the README
  and the metadata of the submission.
- Sub-agents searched the literature. Another checked the report, the README and the metadata against the scan,
  the sources and the Lean code, twice. It confirmed the errors found in the paper, and corrected the account
  of the other formalizations and some statements about the proofs.

Figures, from the start (2026-12-21 23:07 PST) to the commit that completes [`REPORT.md`](REPORT.md)
(2026-12-22 00:15 PST):

- Elapsed time: 1.1 h.
- Sub-agents: 10, at most 3 at once, with 1.1 h of work in all.

| | Tool calls | Output tokens | Input tokens | Cache reads |
| --- | --- | --- | --- | --- |
| Main session | 209 | 0.43 M | 1.31 M | 30 M |
| Sub-agents | 381 | 0.35 M | 2.02 M | 17 M |

- Model calls: Claude Opus 5.6, 139 by the main session and 141 by sub-agents; Claude Haiku 5.5, 3 by a
  sub-agent.

The figures come from the transcript of the session (`session_stats.py` of the skill). They leave out what
came after that commit: these credits, the metadata of the submission and the last checks.
