---
name: the-standard-test-pyramid-defines-the-tiers
description: "Unit, integration and end-to-end mean what the published test pyramid says (Cohn's pyramid as Fowler's site sets it out in The Practical Test Pyramid), never what another repository's notes say about them."
metadata:
  node_type: memory
  type: feedback
  originSessionId: 40521b89-4133-4d6b-9de3-700def87b877
  modified: 2026-11-29T00:57:49.639Z
---

# The standard test pyramid defines the tiers

Whether a deltahdl test is a unit, integration or end-to-end test is decided by the published test pyramid alone: Mike Cohn's pyramid, as Ham Vocke's "The Practical Test Pyramid" on martinfowler.com spells it out. Another repository's memories, such as cladenc's, are never the reference, even where the question compares deltahdl with that repository.

**Why:** The user takes the standard pyramid as the source of truth for these words. A sibling repository's notes add rules of their own on top of it, such as counting only the file system, programs and the network, so reasoning from them answers a different question from the one asked.

**How to apply:** Sort a test by the pyramid's own terms. A unit test checks one subject under test, a function or a class, and may be sociable, using real collaborators that are fast and have no side effects. An integration test checks the code's connection to something outside it, such as the file system, a database or a separate program or service. An end-to-end test drives the whole integrated program through its user interface, which for deltahdl is the `deltahdl` command line, with nothing replaced. Many unit tests, fewer integration tests and very few end-to-end tests make the shape, and each check sits in the lowest tier that can show it. When a comparison with another repository comes up, compare both against the pyramid. See [test-driven-development](test-driven-development.md).
