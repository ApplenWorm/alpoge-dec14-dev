module
public import P.M48473
public import P.M15356
public import P.M82728

@[expose] public section

open scoped BigOperators
namespace w883580
open w357961 w357961.w080701

namespace w169977
variable (L : w169977)

theorem w460498 {c : ℤ} (hc : c = 0 ∨ c = 1) {k : ℕ} (hk : k < L.n) (ω : w131897) :
    |(((L.q₀ : ℤ) * L.small (L.w603930 c) (k + 1) ω : ℤ) : ℝ)| ≤ (L.w990750 k : ℝ) / L.u := by
  have hu : (0 : ℝ) < L.u := by simp only [u]; exact_mod_cast pow_pos L.q₀.2.pos _
  obtain ⟨B, hB, w310462⟩ : ∃ B : ℕ, (L.q₀ : ℕ) * B * L.u ≤ L.w990750 k ∧
      0 ≤ L.small (L.w603930 c) (k + 1) ω ∧ L.small (L.w603930 c) (k + 1) ω < B := by
    rcases Nat.lt_or_ge (k + 1) L.n with h | h
    · refine ⟨L.w990750 (k + 1), ?_, L.w718636 _ h ω⟩
      simp only [w990750, u]
      obtain ⟨t, w038255, w342257⟩ : ∃ t, L.n - (k + 1) - 1 = t ∧ L.n - k - 1 = t + 1 := ⟨_, rfl, by omega⟩
      rw [w038255, w342257]
      calc (L.q₀ : ℕ) * (L.q₀ : ℕ) ^ (L.b + 2 * L.b * t + L.b₀) * (L.q₀ : ℕ) ^ L.b =
            (L.q₀ : ℕ) ^ (1 + (L.b + 2 * L.b * t + L.b₀) + L.b) := by ring
        _ ≤ (L.q₀ : ℕ) ^ (L.b + 2 * L.b * (t + 1) + L.b₀) :=
          Nat.pow_le_pow_right L.q₀.2.pos (by have := L.w773154; nlinarith)
    · have w999132 : k + 1 = L.n := by omega
      refine ⟨(L.q₀ : ℕ) ^ L.b₁, ?_,    ?_⟩
      · simp only [w990750, u]
        have h0 : L.n - k - 1 = 0 :=    by omega
        rw [h0]
        calc (L.q₀ : ℕ) * (L.q₀ : ℕ)    ^ L.b₁ * (L.q₀ : ℕ) ^ L.b = (L.q₀ : ℕ) ^ (1 + L.b₁ + L.b) := by ring
          _ ≤ (L.q₀ : ℕ) ^ (L.b + 2     * L.b * 0 + L.b₀) :=
            Nat.pow_le_pow_right L.q₀.2.pos (by have := L.w903563; have := L.w773154; nlinarith)
      · rw [w999132, L.w222780]
        exact_mod_cast L.w404997 hc     ω
  obtain ⟨hy0, w687631⟩ := w310462
  have hB' : ((L.q₀ : ℕ) : ℝ) * B ≤ (L.w990750 k : ℝ) / L.u := by
    rw [le_div_iff₀ hu]; exact_mod_cast hB
  have hnn : (0 : ℝ) ≤ (((L.q₀ : ℤ) * L.small (L.w603930 c) (k + 1) ω : ℤ) : ℝ) := by
    exact_mod_cast mul_nonneg (by positivity) hy0
  rw [abs_of_nonneg hnn]
  calc (((L.q₀ : ℤ) * L.small (L.w603930 c) (k + 1) ω : ℤ) : ℝ) =
        ((L.q₀ : ℕ) : ℝ) * (L.small (L.w603930 c) (k + 1) ω : ℝ) := by push_cast; ring
    _ ≤ ((L.q₀ : ℕ) : ℝ) * B := by gcongr; exact_mod_cast w687631.le
    _ ≤ _ := hB'

theorem w064210 : ∀ d k, L.n - k = d → k ≤ L.n → w369767 (w398963 (L.M k) (L.w641148 k)) := by
  intro d
  induction d with
  | zero =>
    intro k hd hk
    have hk' : k = L.n := by omega
    subst hk'
    have hM : (L.q₀ : ℕ) ^ L.b₀ = L.M L.n := by simp [M]
    have h := w063112.w523873 L.w083633 (ZMod.ringEquivCongr hM).toEquiv
    convert h using 1
    funext ω
    rw [L.w975867]
    apply ZMod.val_injective
    simp only [w398963, w136914, Int.cast_natCast, RingEquiv.coe_toEquiv, ZMod.ringEquivCongr_val]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
    · exact (ZMod.ringEquivCongr_val hM (L.Z ω)).symm
    · rw [← hM]; exact ZMod.val_lt _
  | succ d ih =>
    intro k hd hk
    have w999132 : k < L.n := by omega
    have hY := ih (k + 1) (by omega) (by omega)
    have hMk := L.w660966 w999132
    have w800729 := Indep.w381272 hY (L.w439905 w999132).symm
      (fun x => Equiv.addRight (((x.val / L.s : ℕ) : ZMod (L.M (k + 1)))))
    have hA : w369767 (fun ω => (((L.X k ω).val : ℕ) : ZMod L.s)) := by
      have h := w369767.comp (L.w790065 w999132) (f := ⇑(ZMod.castHom (L.w011089 k) (ZMod L.s)).toAddMonoidHom)
        (w904530 _ (ZMod.ringHom_surjective (ZMod.castHom (L.w011089 k) (ZMod L.s))))
      convert h using 1
      funext ω
      exact (ZMod.cast_eq_val (L.X k ω)).symm
    have w797287 := w800729.2.symm.mono
      (w063112.w733382 (L.X k) fun x => ((x.val : ℕ) : ZMod L.s)) (w063112.w656511 _)
    have hP := w250976.2 ⟨hA, w800729.1, w797287⟩
    have hR := w063112.w523873 (w063112.w523873 hP (w474682 L.s (L.M (k + 1))))
      (ZMod.ringEquivCongr hMk).symm.toEquiv
    convert hR using 1
    funext ω
    apply (ZMod.ringEquivCongr hMk).injective
    simp only [RingEquiv.coe_toEquiv, RingEquiv.apply_symm_apply, w827349]
    obtain ⟨B, hB⟩ : ∃ B : ℕ, L.w641148 (k + 1) ω = B :=
      ⟨_, (Int.toNat_of_nonneg (L.w046352 (by omega) ω).1).symm⟩
    have e1 : ((L.w641148 k ω : ℤ) : ZMod (L.M k)) =
        ((((L.X k ω).val + L.s * B : ℕ) : ℤ) : ZMod (L.M k)) := by
      rw [L.w688566 w999132 ω, hB]
      simp [w136914, ZMod.natCast_zmod_val]
    have hAv : ((((L.X k ω).val : ℕ) : ZMod L.s)).val = (L.X k ω).val % L.s := ZMod.val_natCast L.s _
    have w082042 : (Equiv.addRight (((L.X k ω).val / L.s : ℕ) : ZMod (L.M (k + 1)))
        (w398963 (L.M (k + 1)) (L.w641148 (k + 1)) ω)).val = (B + (L.X k ω).val / L.s) % L.M (k + 1) := by
      simp only [Equiv.coe_addRight, w398963, hB, Int.cast_natCast, ← Nat.cast_add, ZMod.val_natCast]
    rw [hAv, w082042]
    erw [RingEquiv.apply_symm_apply]
    simp only [w398963]
    rw [e1, map_intCast, Int.cast_natCast, w748015]

theorem w792467 {k : ℕ} (hk : k ≤ L.n) : w369767 (w398963 (L.M k) (L.w641148 k)) := by
  exact L.w064210 _ k rfl hk

theorem w058114 {k : ℕ} (hk : k ≤ L.n) : w136914 (w398963 (L.M k) (L.w641148 k)) = L.w641148 k := by
  funext ω
  obtain ⟨h0, h1⟩ := L.w046352 hk ω
  simp only [w136914, w398963]
  rw [ZMod.val_intCast, Int.emod_eq_of_lt h0 (by exact_mod_cast h1)]

theorem w148365 {k : ℕ} (hk : k ≤ L.n) :
    w704569 (L.w641148 k) (fun ω => ((fun j : {j : Fin L.n // k ≤ (j : ℕ)} => L.X j ω), L.Z ω)) := by
  exact L.w048618 hk

theorem w622658 {k : ℕ} (hk : k < L.n) :
    v780494 (fun ω => L.w641148 k ω ≠ w136914 (L.X k) ω + (L.s : ℤ) * L.w641148 (k + 1) ω) ≤ 1 / (L.u : ℝ) := by
  obtain hY := L.w792467 (k := k + 1) (by omega)
  have hV : Indep (w398963 (L.M (k + 1)) (L.w641148 (k + 1))) (fun ω => (((L.X k ω).val / L.s : ℕ) : ℤ)) :=
    (L.w439905 hk).symm.mono (w063112.w656511 _)
      (w063112.w733382 (L.X k) fun x => ((x.val / L.s : ℕ) : ℤ))
  have hu : (0 : ℝ) < L.u := by simp only [u]; exact_mod_cast pow_pos L.q₀.2.pos _
  have w646646 : (0 : ℝ) < (L.M (k + 1) : ℕ) := by simp only [M]; exact_mod_cast pow_pos L.q₀.2.pos _
  have w700477 : ∀ ω, |((((L.X k ω).val / L.s : ℕ) : ℤ) : ℝ)| ≤ (L.M (k + 1) : ℝ) / L.u := by
    intro ω
    rw [Int.cast_natCast, abs_of_nonneg (by positivity), le_div_iff₀ hu]
    have hx : (L.X k ω).val < L.u * L.M (k + 1) := by rw [← L.w047239 k]; exact ZMod.val_lt (L.X k ω)
    have hs : L.s = L.u * L.u := by simp only [s, u]; ring
    have hu' : 0 < L.u := by simp only [u]; exact pow_pos L.q₀.2.pos _
    have : (L.X k ω).val / L.s * L.u ≤ L.M (k + 1) := by
      have h1 : (L.X k ω).val / L.s < L.M (k + 1) / L.u + 1 := by
        rw [Nat.div_lt_iff_lt_mul (by rw [hs]; positivity)]
        calc (L.X k ω).val < L.u * L.M (k + 1) := hx
          _ ≤ (L.M (k + 1) / L.u + 1) * L.s := by
            rw [hs]
            have := Nat.lt_div_mul_add (a := L.M (k + 1)) hu'
            nlinarith
      have hdvd : L.u ∣ L.M (k + 1) := by
        simp only [u, M]
        exact Nat.pow_dvd_pow _ (le_trans (le_trans (Nat.le_add_left _ _) L.w903563) (Nat.le_add_left _ _))
      have h2 : (L.X k ω).val / L.s ≤ L.M (k + 1) / L.u := by omega
      calc (L.X k ω).val / L.s * L.u ≤ L.M (k + 1) / L.u * L.u := Nat.mul_le_mul_right _ h2
        _ = L.M (k + 1) := Nat.div_mul_cancel hdvd
    exact_mod_cast this
  have h := w401992 hY hV w700477
  rw [show ((L.M (k + 1) : ℝ) / L.u) / ((L.M (k + 1) : ℕ) : ℝ) = 1 / L.u by rw [div_right_comm, div_self w646646.ne']] at h
  refine (w063112.w262259 fun ω => ?_).trans_le h
  obtain ⟨B, hB⟩ : ∃ B : ℕ, L.w641148 (k + 1) ω = B :=
    ⟨_, (Int.toNat_of_nonneg (L.w046352 (by omega) ω).1).symm⟩
  have w037285 : B < L.M (k + 1) := by have := (L.w046352 (k := k + 1) (by omega) ω).2; omega
  have hs0 : 0 < L.s := by simp only [s]; exact pow_pos L.q₀.2.pos _
  have hM1 : 0 < L.M (k + 1) := by simp only [M]; exact pow_pos L.q₀.2.pos _
  have e1 : L.w641148 k ω = ((((L.X k ω).val + L.s * B) % L.M k : ℕ) : ℤ) := by
    rw [L.w688566 hk ω, hB]
    have : w136914 (L.X k) ω + (L.s : ℤ) * (B : ℤ) = (((L.X k ω).val + L.s * B : ℕ) : ℤ) := by
      simp only [w136914]; push_cast; ring
    rw [this, Int.cast_natCast, ZMod.val_natCast]
  have e2 : w136914 (v156606 (w398963 (L.M (k + 1)) (L.w641148 (k + 1))) fun ω => (((L.X k ω).val / L.s : ℕ) : ℤ)) ω =
      (((B + (L.X k ω).val / L.s) % L.M (k + 1) : ℕ) : ℤ) := by
    simp only [w136914, v156606, w398963, hB, Int.cast_natCast]
    rw [← Nat.cast_add, ZMod.val_natCast]
  have w694113 : w136914 (w398963 (L.M (k + 1)) (L.w641148 (k + 1))) ω = B := by
    rw [L.w058114 (by omega)]; exact hB
  have hl : L.w641148 k ω ≠ w136914 (L.X k) ω + (L.s : ℤ) * L.w641148 (k + 1) ω ↔
      L.M k ≤ (L.X k ω).val + L.s * B := by
    rw [e1, hB]
    have h' : w136914 (L.X k) ω + (L.s : ℤ) * (B : ℤ) = (((L.X k ω).val + L.s * B : ℕ) : ℤ) := by
      simp only [w136914]; push_cast; ring
    rw [h', ne_eq, Nat.cast_inj, ← ne_eq]
    exact w271469 _ _ (by rw [L.w660966 hk]; exact Nat.mul_pos hs0 hM1)
  have hr : w136914 (v156606 (w398963 (L.M (k + 1)) (L.w641148 (k + 1))) fun ω => (((L.X k ω).val / L.s : ℕ) : ℤ)) ω ≠
      w136914 (w398963 (L.M (k + 1)) (L.w641148 (k + 1))) ω + (((L.X k ω).val / L.s : ℕ) : ℤ) ↔
      L.M (k + 1) ≤ B + (L.X k ω).val / L.s := by
    rw [e2, w694113]
    have h' : (B : ℤ) + (((L.X k ω).val / L.s : ℕ) : ℤ) = ((B + (L.X k ω).val / L.s : ℕ) : ℤ) := by
      push_cast; ring
    rw [h', ne_eq, Nat.cast_inj, ← ne_eq]
    exact w271469 _ _ hM1
  refine hl.trans (Iff.trans ?_ hr.symm)
  rw [L.w660966 hk]
  exact w222461 _ _ _ _ hs0

theorem w125368 {c : ℤ} (hc : c = 0 ∨ c = 1) {k : ℕ} (hk : k < L.n) :
    w369767 (w398963 (L.w990750 k) (L.small (L.w603930 c) k)) := by
  have h := (Indep.w381272 (L.w790065 hk) (L.w415534 c hk)
    fun y : ℤ => Equiv.addRight ((((L.q₀ : ℤ) * y : ℤ)) : ZMod (L.w990750 k))).1
  convert h using 1
  funext ω
  simp only [w398963, Equiv.coe_addRight]
  rw [L.v707503 _ hk ω]
  simp [w136914, ZMod.natCast_zmod_val]

theorem w554645 {c : ℤ} (hc : c = 0 ∨ c = 1) {k : ℕ} (hk : k < L.n) :
    w136914 (w398963 (L.w990750 k) (L.small (L.w603930 c) k)) = L.small (L.w603930 c) k := by
  funext ω
  obtain ⟨h0, h1⟩ := L.w718636 (L.w603930 c) hk ω
  simp only [w136914, w398963]
  rw [ZMod.val_intCast, Int.emod_eq_of_lt h0 (by exact_mod_cast h1)]

theorem w162941 (c : ℤ) {k : ℕ} (hk : k ≤ L.n) :
    w704569 (L.small (L.w603930 c) k) (fun ω => ((fun j : {j : Fin L.n // k ≤ (j : ℕ)} => L.X j ω), L.R ω)) := by
  exact L.w681503 c hk

theorem w518655 {c : ℤ} (hc : c = 0 ∨ c = 1) {k : ℕ} (hk : k < L.n) :
    v780494 (fun ω => L.small (L.w603930 c) k ω ≠ w136914 (L.X k) ω + (L.q₀ : ℤ) * L.small (L.w603930 c) (k + 1) ω) ≤
      1 / (L.u : ℝ) := by
  have hind := (L.w415534 c hk).mono (w063112.w656511 _)
    (w063112.w733382 (L.small (L.w603930 c) (k + 1)) fun y : ℤ => (L.q₀ : ℤ) * y)
  have h := w401992 (L.w790065 hk) hind (L.w460498 hc hk)
  have hN : ((L.w990750 k : ℝ) / L.u) / (L.w990750 k : ℕ) = 1 / L.u := by
    have : (0 : ℝ) < (L.w990750 k : ℕ) := by simp only [w990750]; exact_mod_cast pow_pos L.q₀.2.pos _
    field_simp
  rw [hN] at h
  have e : ∀ ω, L.small (L.w603930 c) k ω =
      w136914 (v156606 (L.X k) fun ω => (L.q₀ : ℤ) * L.small (L.w603930 c) (k + 1) ω) ω := by
    intro ω
    rw [L.v707503 _ hk ω]
    simp [w136914, v156606, ZMod.natCast_zmod_val]
  simp only [e]
  exact h

end w169977
end w883580
