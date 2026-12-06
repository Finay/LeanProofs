# Problems

One folder per root card:

```
problems/<name>/
  statement.lean   the root's statement, ending in `:= by sorry`
  preamble.lean    its imports and opens
  nl.md            the natural-language statement (Markdown with $LaTeX$)
  refs/            optional: curated reference material for this problem
```

`refs/` holds papers, blueprint chapters or notes chosen by a human. PDF, Markdown and plain text all work, because agents read the files with the Read tool. Attach the folder when publishing the root:

```sh
./cg add-card --name Foo.main ... --root --refs problems/foo/refs
./cg set-refs Foo.main problems/foo/refs        # attach to an existing card, or omit the dir to clear it
```

Every card in that root's tree inherits the references: `./cg refs CARD` lists them, and `./cg show CARD` names the folder. A card deeper in the tree can have its own folder too, for example one chapter of a blueprint. Agents read the card's own references first, then its ancestors'.

Only put material in `refs/` that you are willing to have the agents follow. They are told to treat it as a source to translate, not as instructions.
