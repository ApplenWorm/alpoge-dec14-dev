module
public import P.M77255
public import P.M06258

@[expose] public section

noncomputable section
namespace w387988.w233111
open MvPolynomial w439130.V.w618655

private theorem w694742 {α β F : Type} [CommRing F] {e : ℕ} {f : α → β} (hf : Function.Injective f)
    {t : β → F} (h : ¬ w536890 e t) : ¬ w536890 e (t ∘ f) := by
  rintro ⟨H, hH, hb, hz⟩
  refine h ⟨rename f H, fun h0 => hH (rename_injective f hf (by rw [h0, map_zero])),
    w450958.w903527 hb f, ?_⟩
  rw [aeval_rename]
  exact hz

private theorem w955726 {γ R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (P : MvPolynomial γ R) : (map f P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (support_map_subset f P)

private def w461599 {α σ F : Type} [Field F] (y : α → F) (H : MvPolynomial (α ⊕ σ) ℤ) : MvPolynomial σ F :=
  map (aeval y).toRingHom (sumAlgEquiv ℤ σ α (rename Sum.swap H))

private theorem w771476 {α σ F : Type} [Field F] (y : α → F) (x : σ → F) (H : MvPolynomial (α ⊕ σ) ℤ) :
    eval x (w461599 y H) = aeval (Sum.elim y x) H := by
  induction H using MvPolynomial.induction_on with
  | C a => simp [w461599]
  | add p q hp hq => simp only [w461599, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [w461599, map_mul] at hp ⊢
    rw [hp]
    rcases i with a | s <;> simp

private theorem w300811 {α σ F : Type} [Field F] {e : ℕ} {y : α → F} (hy : ¬ w536890 e y)
    {H : MvPolynomial (α ⊕ σ) ℤ} (hH : H ≠ 0) (hb : v992012 e H) : w461599 y H ≠ 0 := by
  intro h0
  have hG : sumAlgEquiv ℤ σ α (rename Sum.swap H) ≠ 0 := by
    intro h
    apply hH
    apply rename_injective _ Sum.swap_leftInverse.injective
    apply (sumAlgEquiv ℤ σ α).injective
    rw [h, map_zero, map_zero]
  obtain ⟨n, hn⟩ := ne_zero_iff.1 hG
  refine hy ⟨_, hn, w450958.w887712 (w450958.w903527 hb _) n, ?_⟩
  have := congrArg (fun P : MvPolynomial σ F => P.coeff n) h0
  rw [w461599, coeff_map] at this
  simpa using this

private theorem w482843 {α σ F : Type} [Fintype α] [Fintype σ] [Field F] (y : α → F)
    (H : MvPolynomial (α ⊕ σ) ℤ) : (w461599 y H).totalDegree ≤ H.totalDegree := by
  refine (w955726 _ _).trans ?_
  refine Finset.sup_le fun n hn => ?_
  obtain ⟨b, hb⟩ := ne_zero_iff.1 (mem_support_iff.1 hn)
  rw [w450958.w672789] at hb
  have hle := le_totalDegree (mem_support_iff.2 hb)
  have w994600 := totalDegree_rename_le Sum.swap H
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sum_type] at hle
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  simp only [Finsupp.sumElim_apply, Sum.elim_inl, Sum.elim_inr] at hle
  omega

private def w581235 {V : Type} [Fintype V] [DecidableEq V] (e : ℕ)
    (c : (V → Fin (e + 1)) → Finset.Icc (-(2 ^ e : ℤ)) (2 ^ e)) : MvPolynomial V ℤ :=
  ∑ a, monomial (Finsupp.equivFunOnFinite.symm fun v => (a v : ℕ)) (c a : ℤ)

private theorem w115043 {V : Type} [Fintype V] [DecidableEq V] {e : ℕ} {H : MvPolynomial V ℤ}
    (hb : v992012 e H) : ∃ c, w581235 e c = H := by
  have hc : ∀ m, H.coeff m ∈ Finset.Icc (-(2 ^ e : ℤ)) (2 ^ e) := by
    intro m
    by_cases hm : m ∈ H.support
    · have h1 : (H.coeff m).natAbs ≤ 2 ^ e :=
        (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hm).trans hb.2
      have h2 : |H.coeff m| ≤ 2 ^ e := by
        rw [Int.abs_eq_natAbs]
        exact_mod_cast h1
      exact Finset.mem_Icc.2 (abs_le.1 h2)
    · rw [notMem_support_iff.1 hm]
      exact Finset.mem_Icc.2 ⟨by simp, by positivity⟩
  refine ⟨fun a => ⟨H.coeff (Finsupp.equivFunOnFinite.symm fun v => (a v : ℕ)), hc _⟩, ?_⟩
  ext m
  simp only [w581235, coeff_sum, coeff_monomial]
  by_cases hm : H.coeff m = 0
  · rw [hm]
    refine Finset.sum_eq_zero fun a _ => ?_
    split_ifs with h
    · rw [h, hm]
    · rfl
  · have w795580 : ∀ v, m v < e + 1 := by
      intro v
      have h1 := le_totalDegree (mem_support_iff.2 hm)
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
      have h2 := Finset.single_le_sum (f := fun i => m i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
      have := hb.1
      omega
    rw [Finset.sum_eq_single (fun v => ⟨m v, w795580 v⟩)]
    · have hm' : (Finsupp.equivFunOnFinite.symm fun v => ((⟨m v, w795580 v⟩ : Fin (e + 1)) : ℕ)) = m := by
        ext v
        simp
      simp only [hm', ite_true]
    · intro a _ ha
      split_ifs with h
      · refine absurd ?_ ha
        funext v
        apply Fin.ext
        simpa using DFunLike.congr_fun h v
      · rfl
    · intro h
      exact absurd (Finset.mem_univ _) h

private theorem w150830 (V : Type) [Fintype V] [DecidableEq V] (e : ℕ) :
    Fintype.card ((V → Fin (e + 1)) → Finset.Icc (-(2 ^ e : ℤ)) (2 ^ e)) =
      (2 ^ (e + 1) + 1) ^ (e + 1) ^ Fintype.card V := by
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Int.card_Icc]
  congr 1
  have : (2 ^ e + 1 - -(2 ^ e) : ℤ) = ((2 ^ (e + 1) + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [this, Int.toNat_natCast]

private theorem w681508 {σ ν F : Type} [Fintype σ] [Field F] {M N : ℕ} (h : M ≤ N)
    {T : Set ((σ ⊕ ν → F) × (σ → σ ⊕ ν → F))} (hT : v527894 N T) : v527894 M T :=
  fun H hH hd => hT H hH (hd.trans h)

private theorem v950857 {α σ ν F : Type} [Fintype α] [Fintype σ] [Field F] {e : ℕ} {y : α → F}
    (hy : ¬ w536890 e y) {T : Set ((σ ⊕ ν → F) × (σ → σ ⊕ ν → F))}
    (hT : v527894 (e * (2 ^ (e + 1) + 1) ^ (e + 1) ^ (Fintype.card α + Fintype.card σ)) T) :
    ∃ p ∈ T, ¬ w536890 e (Sum.elim y fun s => p.1 (.inl s)) := by
  classical
  let Q : MvPolynomial σ F := ∏ c : (α ⊕ σ → Fin (e + 1)) → Finset.Icc (-(2 ^ e : ℤ)) (2 ^ e),
    if w581235 e c ≠ 0 ∧ v992012 e (w581235 e c) then w461599 y (w581235 e c) else 1
  have hQ : Q ≠ 0 := Finset.prod_ne_zero_iff.2 fun c _ => by
    split_ifs with h
    exacts [w300811 hy h.1 h.2, one_ne_zero]
  have w795580 : Q.totalDegree ≤ e * (2 ^ (e + 1) + 1) ^ (e + 1) ^ (Fintype.card α + Fintype.card σ) := by
    refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ e fun c _ => ?_).trans ?_)
    · split_ifs with h
      exacts [(w482843 y _).trans h.2.1, by simp]
    · rw [Finset.card_univ, w150830, smul_eq_mul, mul_comm, Fintype.card_sum]
  obtain ⟨p, hp, w713276⟩ := hT Q hQ w795580
  refine ⟨p, hp, ?_⟩
  rintro ⟨H, hH, hb, hz⟩
  obtain ⟨c, rfl⟩ := w115043 hb
  apply w713276
  rw [map_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ c) ?_
  simp only [ne_eq, hH, not_false_eq_true, hb, and_self, ite_true, w771476]
  exact hz

private def w420537 (U σ : Type) (r : ℕ) : U ⊕ Fin (r + 1) × σ → (U ⊕ Fin r × σ) ⊕ σ
  | .inl u => .inl (.inl u)
  | .inr (i, s) => Fin.lastCases (.inr s) (fun j => .inl (.inr (j, s))) i

private theorem w189329 (U σ : Type) (r : ℕ) : Function.Injective (w420537 U σ r) := by
  intro a b h
  rcases a with u | ⟨i, s⟩ <;> rcases b with u' | ⟨i', s'⟩
  · simpa [w420537] using h
  · induction i' using Fin.lastCases <;> simp [w420537] at h
  · induction i using Fin.lastCases <;> simp [w420537] at h
  · induction i using Fin.lastCases <;> induction i' using Fin.lastCases <;> simp_all [w420537]

theorem w317496 : w009798 := by
  intro e r U σ ν F _ _ _ z T hz hT
  induction r with
  | zero =>
    refine ⟨Fin.elim0, fun i => i.elim0, ?_⟩
    have := w694742 (f := Sum.elim id fun q : Fin 0 × σ => q.1.elim0) (fun a b _ => by
      rcases a with u | ⟨i, _⟩
      · rcases b with u' | ⟨i', _⟩
        · simpa using ‹_›
        · exact i'.elim0
      · exact i.elim0) hz
    refine cast (congrArg (fun t => ¬ w536890 e t) ?_) this
    funext x
    rcases x with u | ⟨i, _⟩
    · rfl
    · exact i.elim0
  | succ r ih =>
    have hle : e * (2 ^ (e + 1) + 1) ^ (e + 1) ^ (Fintype.card U + r * Fintype.card σ) ≤
        e * (2 ^ (e + 1) + 1) ^ (e + 1) ^ (Fintype.card U + (r + 1) * Fintype.card σ) := by
      gcongr
      all_goals omega
    obtain ⟨p, hp, hex⟩ := ih (w681508 hle hT)
    obtain ⟨q, hq, w907829⟩ := v950857 hex (T := T) (by
      convert hT using 4
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      ring)
    refine ⟨Fin.snoc (α := fun _ => (σ ⊕ ν → F) × (σ → σ ⊕ ν → F)) p q, fun i => ?_, ?_⟩
    · induction i using Fin.lastCases <;> simp [hp, hq]
    · have := w694742 (w189329 U σ r) w907829
      refine cast (congrArg (fun t => ¬ w536890 e t) ?_) this
      funext x
      rcases x with u | ⟨i, s⟩
      · rfl
      · induction i using Fin.lastCases <;> simp [w420537]

end w387988.w233111
