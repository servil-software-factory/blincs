module
-- Order the auto-named discriminant instances for the repeated Mode
-- and Dispatch types after the Host, Farms and Office slices.
public import Office.Types
@[expose] public section
open Aeneas Aeneas.Std

/-- Unconstrained callee results at the release gate. Reuse the existing
    carriers, not the `dev` implementations of the callees. A draw is
    represented by its response, including failure, as in `Host`. -/
class ReleaseOps where
  derive : rust_host.params.SecretKey → rust_host.params.PublicKey → blincs_verify.K →
    Slice U8 → Result (blincs_verify.K × blincs_verify.K)
  sign : rust_host.Signet → blincs_verify.K → blincs_verify.K → rust_host.Imprint → Result rust_host.Imprint
  check : rust_host.engine.HashEngine → blincs_verify.Block → blincs_verify.K → rust_host.Imprint → Result Bool
