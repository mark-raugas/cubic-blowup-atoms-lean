module

public import CubicBlowupAtoms.BlowupAlgebraCert
public import CubicBlowupAtoms.BlowupAlgebraCertLine
public import CubicBlowupAtoms.BlowupAlgebraCertPoint
public import CubicBlowupAtoms.BlowupLine
public import CubicBlowupAtoms.BlowupLineConifold
public import CubicBlowupAtoms.BlowupLineGKZ
public import CubicBlowupAtoms.BlowupLineH2in
public import CubicBlowupAtoms.BlowupLineKTheory
public import CubicBlowupAtoms.BlowupLineODE
public import CubicBlowupAtoms.BlowupLinePropO
public import CubicBlowupAtoms.BlowupLineRoots
public import CubicBlowupAtoms.BlowupLineSpectrum
public import CubicBlowupAtoms.BlowupLineThreefold
public import CubicBlowupAtoms.BlowupPlane
public import CubicBlowupAtoms.BlowupPlaneH2
public import CubicBlowupAtoms.BlowupPlaneH3
public import CubicBlowupAtoms.BlowupPlaneKTheory
public import CubicBlowupAtoms.BlowupPlaneODE
public import CubicBlowupAtoms.BlowupPlaneRoots
public import CubicBlowupAtoms.BlowupPlaneSigmaODE
public import CubicBlowupAtoms.BlowupPlaneSpectrum
public import CubicBlowupAtoms.BlowupPoint
public import CubicBlowupAtoms.BlowupPointA2
public import CubicBlowupAtoms.BlowupPointConvergence
public import CubicBlowupAtoms.BlowupPointFamily
public import CubicBlowupAtoms.BlowupPointH1H2
public import CubicBlowupAtoms.BlowupPointKTheory
public import CubicBlowupAtoms.BlowupPointODE
public import CubicBlowupAtoms.BlowupPointRanks
public import CubicBlowupAtoms.BlowupPointSlopes
public import CubicBlowupAtoms.BlowupPointSpectrum
public import CubicBlowupAtoms.BlowupThreefold
public import CubicBlowupAtoms.BlowupThreefoldKTheory
public import CubicBlowupAtoms.BlowupThreefoldMirror
public import CubicBlowupAtoms.BlowupThreefoldODE
public import CubicBlowupAtoms.BlowupThreefoldParam
public import CubicBlowupAtoms.BlowupThreefoldSlopes
public import CubicBlowupAtoms.BlowupThreefoldSpectrum
public import CubicBlowupAtoms.BlowupToricFamily
public import CubicBlowupAtoms.ComplexRootCert
public import CubicBlowupAtoms.EntryOpenScope
public import CubicBlowupAtoms.EntryTimeExplicit
public import CubicBlowupAtoms.G3Holds
public import CubicBlowupAtoms.G4Classes
public import CubicBlowupAtoms.G4Clifford
public import CubicBlowupAtoms.G4Holds
public import CubicBlowupAtoms.G4Natural
public import CubicBlowupAtoms.G4OMinusOne
public import CubicBlowupAtoms.GapAngle
public import CubicBlowupAtoms.GapAngleModels
public import CubicBlowupAtoms.GeneralCentresAlgebra
public import CubicBlowupAtoms.GeneralCentresBlowupPoint
public import CubicBlowupAtoms.GeneralCentresCharges
public import CubicBlowupAtoms.GeneralCentresCubicSurface
public import CubicBlowupAtoms.GeneralCentresE6
public import CubicBlowupAtoms.GeneralCentresFormalMonodromy
public import CubicBlowupAtoms.GluingWindows
public import CubicBlowupAtoms.KrzPlane
public import CubicBlowupAtoms.PolyRootCert
public import CubicBlowupAtoms.ProductPathLimit
public import CubicBlowupAtoms.RaysBlowupPoint
public import CubicBlowupAtoms.RaysBlowupThreefold
public import CubicBlowupAtoms.RaysCubic
public import CubicBlowupAtoms.RaysMutation
public import CubicBlowupAtoms.Transport
public import CubicBlowupAtoms.TransportLineThreefold
public import CubicBlowupAtoms.WallsBeforeEntry
public import CubicBlowupAtoms.WallsFourfold
public import CubicBlowupAtoms.WallsOmegaStable

/-!
# CubicBlowupAtoms: Lean 4 formalization for "Atoms of cubic threefolds and fourfolds under blow-up"

M. Raugas, *Atoms of cubic threefolds and fourfolds under blow-up*, the follow-on paper to
arXiv:2608.12191v4. This file imports every module of the library.

The library depends on `K3Atoms`, release 4.1.0 of k3-atoms-lean (the formalization of
arXiv:2608.12191v4, in the Lean module system), as a Lake package, and uses its modules through that dependency. The modules
here are named `CubicBlowupAtoms.*`; their declarations keep the namespaces `K3Atoms.*`.

Mathlib and Tau Ceti have no derived categories of coherent sheaves, semiorthogonal
decompositions or concrete stability conditions, so each result is proved outright or proved in
an abstract model whose fields are its inputs: the cited categorical inputs, and the steps of the
paper that are not formalized. Each module docstring says which. The docstrings name the results
of the paper by their LaTeX labels, and
`docs/APRIME-RESULTS-MAP.md` lists them by the sections of the paper.
-/
