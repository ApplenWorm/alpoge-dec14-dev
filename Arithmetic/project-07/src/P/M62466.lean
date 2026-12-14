module
public import P.M71108
public import P.M66454

@[expose] public section

namespace w387988

open UpperHalfPlane Matrix
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

private lemma w378499 (hp : 7 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 p).mp h2)
  omega

private lemma w379711 (hp : 7 ≤ p) (M : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    (M - (M.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))).trace = 0 := by
  have h2 := w378499 hp
  rw [trace_sub, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
  push_cast
  field_simp
  ring

private lemma w278446 (M : Matrix (Fin 2) (Fin 2) (ZMod p))
    (h : M - (M.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) = 0) :
    M = (M.trace / 2) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) :=
  sub_eq_zero.mp h

private lemma w816539 (hp : 7 ≤ p) (G : Subgroup (GL (Fin 2) (ZMod p)))
    (m : ℕ) (hm : m ≤ 60) (J : Fin m → Matrix (Fin 2) (Fin 2) (ZMod p))
    (w513829 : ∀ k, J k ≠ 0 ∧ (J k).trace = 0)
    (hcov : ∀ g ∈ G, (∀ s : ZMod p, (g : Matrix (Fin 2) (Fin 2) (ZMod p)) ≠ s • 1) →
      ∃ (k : Fin m) (c : ZMod p), (g : Matrix (Fin 2) (Fin 2) (ZMod p)) * J k = c • (J k * g)) :
    ∃ (m : ℕ) (a : Fin m → ZMod p) (J : Fin m → Matrix (Fin 2) (Fin 2) (ZMod p)), m ≤ 60 ∧
      (∀ k, J k ≠ 0 ∧ (J k).trace = 0 ∧ (a k = 1 ∨ a k = 2) ∧ (a k • 1 + J k).det ≠ 0) ∧
      ∀ g ∈ G, (∀ s : ZMod p, (g : Matrix (Fin 2) (Fin 2) (ZMod p)) ≠ s • 1) →
        ∃ (k : Fin m) (c : ZMod p), (g : Matrix (Fin 2) (Fin 2) (ZMod p)) * J k = c • (J k * g) := by
  have ha k := w342464 (by omega) (J k) (w513829 k).2
  choose a w967188 w447542 using ha
  exact ⟨m, a, J, hm, fun k => ⟨(w513829 k).1, (w513829 k).2, w967188 k, w447542 k⟩, hcov⟩

theorem w440756 (hD : w275742) (hp : 7 ≤ p) (G : Subgroup (GL (Fin 2) (ZMod p)))
    (hG : ¬ ∀ s : SL(2, ZMod p), (s : GL (Fin 2) (ZMod p)) ∈ G) :
    ∃ (m : ℕ) (a : Fin m → ZMod p) (J : Fin m → Matrix (Fin 2) (Fin 2) (ZMod p)), m ≤ 60 ∧
      (∀ k, J k ≠ 0 ∧ (J k).trace = 0 ∧ (a k = 1 ∨ a k = 2) ∧ (a k • 1 + J k).det ≠ 0) ∧
      ∀ g ∈ G, (∀ s : ZMod p, (g : Matrix (Fin 2) (Fin 2) (ZMod p)) ≠ s • 1) →
        ∃ (k : Fin m) (c : ZMod p), (g : Matrix (Fin 2) (Fin 2) (ZMod p)) * J k = c • (J k * g) := by
  classical
  rcases hD p G with w862524 | ⟨-, hidx⟩ | ⟨ψ, w774950, w032352, hψ⟩
  · exact absurd w862524 hG
  · set Z := Subgroup.center (GL (Fin 2) (ZMod p)) with w512847
    let e := Finite.equivFin (G ⧸ Z.subgroupOf G)
    let rep : Fin (Nat.card (G ⧸ Z.subgroupOf G)) → Matrix (Fin 2) (Fin 2) (ZMod p) :=
      fun k => ((((e.symm k).out : G) : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p))
    let F : Fin (Nat.card (G ⧸ Z.subgroupOf G)) → Matrix (Fin 2) (Fin 2) (ZMod p) :=
      fun k => rep k - ((rep k).trace / 2) • 1
    let J : Fin (Nat.card (G ⧸ Z.subgroupOf G)) → Matrix (Fin 2) (Fin 2) (ZMod p) :=
      fun k => if F k = 0 then !![1, 0; 0, -1] else F k
    refine w816539 hp G _ hidx J (fun k => ?_) (fun g w839725 hg => ?_)
    · by_cases hk : F k = 0
      · simp only [J, hk, ite_true]
        refine ⟨fun h => ?_, ?_⟩
        · have := congrFun (congrFun h 0) 0
          simp at this
        · simp [trace_fin_two]
      · simp only [J, hk, ite_false]
        exact ⟨hk, w379711 hp (rep k)⟩
    · let g' : G := ⟨g, w839725⟩
      obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (Z.subgroupOf G) g'
      have w088749 : ((h : G) : GL (Fin 2) (ZMod p)) ∈ Z := Subgroup.mem_subgroupOf.mp h.2
      obtain ⟨s, hs⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mp w088749
      set k := e (QuotientGroup.mk g')
      have hrep : rep k = s • (g : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
        have hk : e.symm k = QuotientGroup.mk g' := e.symm_apply_apply _
        simp only [rep, hk, hh]
        rw [Subgroup.coe_mul, Units.val_mul, ← hs, scalar_apply, ← smul_one_eq_diagonal,
          Matrix.mul_smul, mul_one]
      have hF : F k ≠ 0 := by
        intro h0
        have w890153 := w278446 (rep k) h0
        have hs0 : s ≠ 0 := by
          rintro rfl
          have hu := (((e.symm k).out : G) : GL (Fin 2) (ZMod p)).isUnit
          have : rep k = 0 := by rw [hrep, zero_smul]
          simp only [rep] at this
          rw [this] at hu
          exact not_isUnit_zero hu
        apply hg (s⁻¹ * ((rep k).trace / 2))
        rw [mul_smul, ← w890153, hrep, smul_smul, inv_mul_cancel₀ hs0, one_smul]
      refine ⟨k, 1, ?_⟩
      rw [show J k = F k by simp [J, hF], one_smul]
      simp only [F, hrep]
      simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]
  · have ha := w342464 (by omega) ψ w032352
    refine w816539 hp G 1 (by norm_num) (fun _ => ψ) (fun _ => ⟨w774950, w032352⟩)
      (fun g w839725 _ => ?_)
    obtain ⟨c, hc⟩ := hψ g w839725
    exact ⟨0, c, hc⟩

end w387988
