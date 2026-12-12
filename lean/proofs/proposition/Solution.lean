-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.Quantum.Codes.StabilizerExtensionQuaternaryMinimalLength

open D5.S3.Quantum.Codes.StabilizerExtensionQuaternaryMinimalLength

/-- Both weights count the same nonzero coordinates for any equality decision instance. -/
private theorem mahmoud_weight_eq {n : ℕ} (u : MahmoudQuaternary.Word n)
    (decEq : ∀ _ : Fin n, DecidableEq MahmoudQuaternary.Label) :
    @hammingNorm (Fin n) (fun _ => MahmoudQuaternary.Label) inferInstance decEq
        (fun _ => inferInstance) u = MahmoudQuaternary.weight u := by
  unfold hammingNorm MahmoudQuaternary.weight
  exact congrArg Finset.card (Finset.filter_congr fun _ _ => Iff.rfl)

private theorem mahmoud_selfOrthogonal_eq {n : ℕ} (C : AddSubgroup (MahmoudQuaternary.Word n)) :
    selfOrthogonal C = MahmoudQuaternary.selfOrthogonal C := rfl

private theorem mahmoud_qep_eq (n : ℕ) : QEP n = MahmoudQuaternary.QEP n := by
  apply propext
  simp only [QEP, MahmoudQuaternary.QEP, mahmoud_selfOrthogonal_eq, qepWitness]
  constructor <;> intro h C D hC hD f hw
  all_goals
    obtain ⟨π, τ, hdet, hact⟩ := h C D hC hD f (by
      intro u
      simpa only [mahmoud_weight_eq] using hw u)
    refine ⟨π, τ, hdet, ?_⟩
    intro u i
    simpa only [Matrix.fin_two_smul_prod, MahmoudQuaternary.matrixAct] using hact u i

private theorem mahmoud_qepAdd_eq (n : ℕ) : QEPAdd n = MahmoudQuaternary.QEPAdd n := by
  apply propext
  simp only [QEPAdd, MahmoudQuaternary.QEPAdd, mahmoud_selfOrthogonal_eq]
  constructor <;> intro h C D hC hD f hw
  all_goals
    exact h C D hC hD f (by
      intro u
      simpa only [mahmoud_weight_eq] using hw u)

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  simpa only [claim, wishpool_target_prop, mahmoud_qep_eq, mahmoud_qepAdd_eq] using result
