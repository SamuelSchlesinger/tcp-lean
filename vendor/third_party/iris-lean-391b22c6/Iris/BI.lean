/-
Copyright (c) The Iris-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
-- Modified by Google LLC: Trim `Iris.BI` umbrella imports to the 17 vendored BI modules (excluding `Embedding`, `MonPred`, and `SbiUnfold`, which depend on `Iris.ProofMode`).
module

public import Iris.BI.BI
public import Iris.BI.BIBase
public import Iris.BI.BigOp
public import Iris.BI.Classes
public import Iris.BI.Cmra
public import Iris.BI.DerivedLaws
public import Iris.BI.DerivedLawsLater
public import Iris.BI.Extensions
public import Iris.BI.Instances
public import Iris.BI.InternalEq
public import Iris.BI.Notation
public import Iris.BI.Plainly
public import Iris.BI.SIProp
public import Iris.BI.Sbi
public import Iris.BI.Telescopes
public import Iris.BI.Updates
public import Iris.BI.WeakestPre
