/-
Copyright (c) 2026 Jesse Alama. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Alama
-/

module

public import Cslib.Logics.Kleene.Basic
public import Mathlib.Topology.Order

/-! # Topology on the truth values of Kleene's strong three-valued logic

`Kleene.Value` is given the discrete topology, as Mathlib does for `Bool` and `SignType`. A
function space into `Kleene.Value`, such as the space of valuations, is then a product of finite
discrete spaces, and so compact.

## Implementation notes

This file depends only on `Cslib.Logics.Kleene.Basic`. It is a candidate for CSLib, next to that
file.
-/

@[expose] public section

namespace Cslib.Logic.Kleene

instance : TopologicalSpace Value := ⊥

instance : DiscreteTopology Value := ⟨rfl⟩

end Cslib.Logic.Kleene
