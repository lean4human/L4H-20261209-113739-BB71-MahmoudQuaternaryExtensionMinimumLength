-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.Quantum.Codes.StabilizerExtensionQuaternaryMinimalLength

/-- The two weight definitions count the same coordinates using different decision instances. -/
private theorem mahmoud_weight_eq {n : ℕ} (u : MahmoudQuaternary.Word n)
    (decEq : ∀ _ : Fin n, DecidableEq MahmoudQuaternary.Label) :
    @hammingNorm (Fin n) (fun _ => MahmoudQuaternary.Label) inferInstance decEq
        (fun _ => inferInstance) u = MahmoudQuaternary.weight u := by
  unfold hammingNorm MahmoudQuaternary.weight
  exact congrArg Finset.card (Finset.filter_congr fun _ _ => Iff.rfl)

open D5.S3.Quantum.Codes.StabilizerExtensionQuaternaryMinimalLength in
theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply result
  simpa only [claim, wishpool_target_prop,
    QEP, QEPAdd, qepWitness, selfOrthogonal, symp, tr,
    MahmoudQuaternary.QEP, MahmoudQuaternary.QEPAdd, MahmoudQuaternary.selfOrthogonal,
    MahmoudQuaternary.traceSymplectic, MahmoudQuaternary.matrixAct,
    Matrix.fin_two_smul_prod, mahmoud_weight_eq] using h
