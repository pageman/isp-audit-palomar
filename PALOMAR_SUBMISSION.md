# PALOMAR_SUBMISSION.md — the runbook for this submission

This file says what has been done, what is left, and exactly how each remaining step is
performed. It is written for a person with a GitHub account, a Palomar account, and the
repository in front of them.

State as of 2026-12-14 14:40 UTC: **the package is submitted and mechanically verified, and the
registry's editorial review then rejected it.** The verification run passed with no errors and no
warnings; the editorial review identified blocking problems, and the registry refuses to register a
review that does. Nothing is registered, and there is no registry entry, permalink or badge for this
package. The remedy is a strengthened package and a fresh submission, which is the author's decision.

## 0. What is ready

| item | state |
|---|---|
| `IspAudit/Challenge.lean` (10 propositions, `sorry`) | written |
| `IspAudit/Solution.lean` (the same 10, proved) | written |
| `comparator.json`, `formalization.yaml`, project files, licences | written |
| `check_package.py --self-test` | 12 negative controls fire; the package passes |
| GitHub repository for the submission | created: `pageman/isp-audit-palomar` |
| Submitted commit | `96aacc76a6d683534762c29065c3b1885152d540` |
| Palomar mechanical preflight (GitHub Actions) | run `49240793476`: `status: pass` |
| Palomar intake (`POST /api/submit` … `POST /api/verify`) | done; `submission_id k7mx6ujf6tr7` |
| Palomar verification (the registry's own run) | run `49241657554`: conclusion `success`, report `status: pass`, `errors: []`, `warnings: []` |
| Kernels that accepted the export | `con-ron` (12632 declarations, `--verified`) and NanoDa (advisory) |
| Licence | declared `CC-BY-SA-4.0`; detected `CC-BY-SA-4.0` |
| Proof artifacts | the `palomar-verify-…` tag is deleted, and the secret gist was deleted on 14 December 2026 |
| Editorial review | **done — rejected** (2026-12-14 11:04 UTC); digest `e6203eca…` |
| Metadata correction | `formalization.yaml` no longer calls the ten propositions new, and now records the review's outcome; corrected in a commit after the submitted one |
| Registration (`POST /register`) | **refused**: the registry will not register a review that identified blocking problems |

The verification report is public, as the registry's workflow is public:
<https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/49241657554>. It carries the
repository, the commit and the authorisation relationship, and no review text: the review stays
private until the submitter chooses to register it.

An unsandboxed local `lake comparator` run against the same commit and the same
`comparator.json` also returned `judgement: accepted`, with the statement comparison, the axiom
check and both kernel replays succeeding. That run is a local check, not the registry's
verdict, and it is not a mathematical claim: a green build is not correctness.

## 1. The repository

Palomar records an exact commit of a **public GitHub repository**. The repository must contain
*only* this package: the registry's intake scans every regular committed Lean source file in the
submitted repository and requires a `module` header and a length under 10,000 lines, so a
repository that also carried the audit bundle's cards (which are deliberately un-modified
evidence, with fixed line anchors) would be refused at intake.

Every Lean file in the package carries the **bare** `module` keyword. Lean 4.37's module system takes
the module name from the file path, so `IspAudit/Challenge.lean` *is* the module `IspAudit.Challenge`;
the named form (`module IspAudit.Challenge`) is a syntax error at the pinned toolchain — Lean reports
"unexpected identifier; expected command" and then refuses the `public import` that follows it. The
registry's own `has_module_header` accepts the keyword in either form, so the bare form is both the
only form that compiles and a form the registry accepts.

The second requirement is that each file's declarations sit in an `@[expose] public section`. In Lean
4.37's module system a module's declarations do not reach an importer otherwise. The files still
elaborate and the build still succeeds without it, but the Comparator's export then fails with
`Constant IspAudit.card_sqrt2_lt_three_halves not found in environment`. Mathlib writes
`@[expose] public section` in every file. The package's checker now tests for it, with its own
negative control.

* name: `isp-audit-palomar` under the `pageman` account;
* public;
* one branch, `main`;
* no `.lake`, no compiled artifacts, no submodules, no Lean symlinks.

## 2. The mechanical preflight

The registry's own reusable workflow is called from this repository:

~~~yaml
jobs:
  palomar-preflight:
    uses: PalomarRegistry/PalomarSubmission/.github/workflows/submission.yml@e54accd4d2753bddebc7a485cad6f6ca73ec6df5
    with:
      repository: ${{ github.repository }}
      commit: ${{ github.sha }}
      pipeline_commit: e54accd4d2753bddebc7a485cad6f6ca73ec6df5
      request_id: ispaudit0001
      mode: full
      execution_profile: palomar-standard-v1
      options: '{"comparator_config_path":"comparator.json","authorization_relationship":"I am a responsible author or maintainer"}'
~~~

Both the `uses` reference and the `pipeline_commit` input carry the same full commit, as the
registry requires. `request_id` is exactly twelve lowercase alphanumeric characters. The
options JSON carries the repository-relative Comparator path and the authorization relationship;
because the project sits at the repository root and the metadata at `formalization.yaml`, no
`project_path` or `formalization_metadata_path` is needed.

Run it by pushing, or with *Run workflow*. Read the job summary and the report artifact. Submit
only when the report says `status: pass`. A passing preflight is advisory: it does not render
the Challenge, does not review, and does not register.

If preparation reports an input error, the summary names the input to correct; correct it and
rerun against the same source commit. A local `lake build`, a repository-specific CI job, or a
standalone Comparator run is **not** equivalent to this workflow.

## 3. The intake: five steps, six calls

This is the `gh` path, which proves that whoever submits can write to the repository. It does
not establish that the submitter is the author; the registry records that difference, and the
relationship label in `options` is a claim about the author, recorded permanently.

An ordinary submission needs a GitHub credential that can **create a tag** in the submitted
repository — a classic personal access token with the `repo` scope. A GitHub App installation
token or a fine-grained token without `repo` cannot create the ref, and the registry refuses a
substitution: a commit status would not prove write access, and declaring a login proves
nothing. If that credential is not available, the browser sign-in flow must be done by the
author instead; an agent must not drive that flow.

~~~bash
# 1 — intake
curl -sS -X POST https://submit.palomar-registry.org/api/submit \
  -H "Content-Type: application/json" \
  -d '{"repository":"pageman/isp-audit-palomar","commit":"<40 hex>","comparator_config_path":"comparator.json","authorization_relationship":"maintainer"}'
#    -> {"pending_secret":"…","challenge":"…","instructions":"…"}

# 2 — the ref that proves write access
gh api -X POST repos/pageman/isp-audit-palomar/git/refs \
  -f ref=refs/tags/palomar-verify-<challenge> -f sha=<40 hex>

# 3 — the secret gist that names the account
echo '{"public":false,"files":{"palomar.txt":{"content":"<challenge>"}}}' \
  | gh api -X POST gists --input -

# 4 — verify
curl -sS -X POST https://submit.palomar-registry.org/api/verify \
  -H "Content-Type: application/json" \
  -d '{"pending_secret":"…","gist_id":"…"}'
#    -> {"submission_id":"…","access_token":"…"}

# 5 — clean up, two calls
gh api -X DELETE repos/pageman/isp-audit-palomar/git/refs/tags/palomar-verify-<challenge>
gh api -X DELETE gists/<gist_id>
~~~

Rules that matter:

* steps 1 to 4 are one sitting; an intake nobody returns to is discarded fifteen minutes after
  step 1;
* each call that takes an attempt spends one of ten attempts, whether or not the proof then
  holds — so do not call step 1 until the rest can be done at once;
* the gist must be **secret** and must not predate the intake by more than a minute;
* the `access_token` from step 4 is a credential: it reads the private review and it can
  register the submission permanently. It is never pasted anywhere public, including a pull
  request or an issue, before registration;
* the browser sign-in must not be driven by an agent.

## 4. Monitoring, and the review

~~~bash
curl -sS https://submit.palomar-registry.org/api/submission -H "Authorization: Bearer <access_token>"
curl -sS https://submit.palomar-registry.org/api/review      -H "Authorization: Bearer <access_token>"
~~~

Poll at a human pace: about once a minute while something is running, once every five minutes
while the status is `awaiting-review` or `review-ready`. The review is private to the token
holder.

The review is a filter. It can find a blocking problem, or find none; it does not accept,
approve, endorse or register anything, and finding no blocking problem does not validate the
underlying mathematics or claim novelty.

## 5. Registration

Registration is the author's decision, and it is permanent. It happens only after the author has
read the review.

~~~bash
curl -sS -X POST https://submit.palomar-registry.org/register \
  -H "Authorization: Bearer <access_token>" -H "Content-Type: application/json" \
  -d '{"review_sha256":"<the digest from the review>"}'
~~~

Until that call is made, the submission can still be withdrawn with `POST /withdraw`.

## 6. If the preflight fails

* *`challenge.untrusted_imports`* — the Challenge imports something outside Lean core and the
  allow-listed canonical repositories. The only fix is to remove that import; the statements in
  this package are deliberately Mathlib-only for exactly this reason.
* *a build error* — read the report artifact. The Lean toolchain is pinned to
  `v4.37.0-rc2` and Mathlib to `bcc06535f883616dc5bbe0d6717b96c876d316f6`; the toolchain must
  match the one in the resolved Mathlib revision, and it does.
* *a Comparator mismatch* — the statements of a proposition differ between the two files, or a
  compared name is missing from one of them. `check_package.py --self-test` catches both
  locally, before any CI time is spent.
* *a timeout or an out-of-memory report* — address the reported condition and rerun.
