import Mathlib
import P.M82902

set_option autoImplicit false

namespace w581521.v169275
open scoped Matrix

section w683780
variable {κ : Type} [Field κ] {p : ℕ} [Fact p.Prime] [CharP κ p] {r : ℕ}

def w887268 (y : Fin r → κ) (e : Fin r → ℕ) : κ := ∏ j, y j ^ e j

theorem w821962 (y : Fin r → κ) (D : Fin r → Derivation ℤ κ κ) (hD : (Matrix.of fun i b => D i (y b)) = 1)
    (i b : Fin r) : D i (y b) = if i = b then 1 else 0 := by
  have h := congrFun (congrFun hD i) b
  simpa [Matrix.of_apply, Matrix.one_apply] using h

theorem w491661 {ι : Type} (E : Derivation ℤ κ κ) (s : Finset ι) (f : ι → κ)
    (h : ∀ j ∈ s, E (f j) = 0) : E (∏ j ∈ s, f j) = 0 :=
  Finset.prod_induction f (fun a => E a = 0)
    (fun a b ha hb => by rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero])
    (Derivation.map_one_eq_zero E) h

theorem w030832 (y : Fin r → κ) (D : Fin r → Derivation ℤ κ κ)
    (hD : (Matrix.of fun i b => D i (y b)) = 1) (i : Fin r) (e : Fin r → ℕ) :
    D i (w887268 y e) = (e i : κ) * w887268 y (Function.update e i (e i - 1)) := by
  unfold w887268
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => y j ^ Function.update e i (e i - 1) j) (Finset.mem_univ i)]
  have hR : (∏ j ∈ Finset.univ.erase i, y j ^ Function.update e i (e i - 1) j) =
      ∏ j ∈ Finset.univ.erase i, y j ^ e j :=
    Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hk : D i (∏ j ∈ Finset.univ.erase i, y j ^ e j) = 0 := by
    refine w491661 (D i) _ _ fun j hj => ?_
    rw [Derivation.leibniz_pow, w821962 y D hD, if_neg (Ne.symm (Finset.ne_of_mem_erase hj)),
      smul_zero, smul_zero]
  rw [hR, Derivation.leibniz, hk, Derivation.leibniz_pow, w821962 y D hD, if_pos rfl,
    Function.update_self]
  simp only [smul_eq_mul, nsmul_eq_mul, mul_zero, zero_add, mul_one]
  ring

theorem w280630 (y : Fin r → κ) (D : Fin r → Derivation ℤ κ κ)
    (hD : (Matrix.of fun i b => D i (y b)) = 1) (i : Fin r) (c : κ) (hc : D i c = 0)
    (e : Fin r → ℕ) (k : ℕ) :
    (⇑(D i))^[k] (c * w887268 y e) =
      c * ((e i).descFactorial k : κ) * w887268 y (Function.update e i (e i - k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Derivation.leibniz, w030832 y D hD, Derivation.leibniz, hc,
      Derivation.map_natCast]
    simp only [Function.update_self, Function.update_idem, smul_eq_mul, mul_zero, add_zero,
      Nat.descFactorial_succ, Nat.cast_mul, Nat.sub_sub]
    ring

def w713624 (D : Fin r → Derivation ℤ κ κ) (b : Fin r → ℕ) (l : List (Fin r)) : Module.End ℤ κ :=
  (l.map fun i => ((D i : κ →ₗ[ℤ] κ)) ^ (b i)).prod

theorem w401993 (y : Fin r → κ) (D : Fin r → Derivation ℤ κ κ)
    (hD : (Matrix.of fun i b => D i (y b)) = 1) (b : Fin r → ℕ) (c : κ) (hc : ∀ j, D j c = 0)
    (l : List (Fin r)) (hl : l.Nodup) (e : Fin r → ℕ) :
    w713624 D b l (c * w887268 y e) =
      c * (((l.map fun i => (e i).descFactorial (b i)).prod : ℕ) : κ) *
        w887268 y (fun j => if j ∈ l then e j - b j else e j) := by
  induction l with
  | nil => simp [w713624]
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    simp only [w713624] at ih ⊢
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, ih hl.2, Module.End.pow_apply,
      Derivation.coeFn_coe]
    have hc' : D i (c * (((l.map fun i => (e i).descFactorial (b i)).prod : ℕ) : κ)) = 0 := by
      rw [Derivation.leibniz, hc, Derivation.map_natCast, smul_zero, smul_zero, add_zero]
    rw [w280630 y D hD i _ hc']
    have he : (if i ∈ l then e i - b i else e i) = e i := if_neg hl.1
    rw [he, List.map_cons, List.prod_cons, Nat.cast_mul]
    have hu : Function.update (fun j => if j ∈ l then e j - b j else e j) i (e i - b i) =
        fun j => if j ∈ i :: l then e j - b j else e j := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · rw [Function.update_of_ne hj]; simp [hj]
    rw [hu]
    ring

theorem w428165 (y : Fin r → κ) (D : Fin r → Derivation ℤ κ κ)
    (hD : (Matrix.of fun i b => D i (y b)) = 1) :
    LinearIndependent (frobenius κ p).fieldRange (fun a : Fin r → Fin p => ∏ i, y i ^ (a i).1) := by
  classical
  have hp : p.Prime := Fact.out
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra w713276
  push_neg at w713276
  obtain ⟨a1, w350689⟩ := w713276
  have hS : (Finset.univ.filter fun a => g a ≠ 0).Nonempty := ⟨a1, by simp [w350689]⟩
  obtain ⟨a0, w877014, hmax⟩ := (Finset.univ.filter fun a => g a ≠ 0).exists_max_image
    (fun a => ∑ i, (a i).1) hS
  have ha0 : g a0 ≠ 0 := (Finset.mem_filter.mp w877014).2
  have hc : ∀ a j, D j ((g a : κ)) = 0 := by
    intro a j
    obtain ⟨z, hz⟩ := RingHom.mem_fieldRange.mp (g a).2
    rw [← hz]
    change D j (z ^ p) = 0
    rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  have hg' : ∑ a, (g a : κ) * w887268 y (fun i => (a i).1) = 0 := by
    rw [← hg]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Subfield.smul_def, smul_eq_mul]
    rfl
  have h1 := congrArg (w713624 D (fun i => (a0 i).1) (List.finRange r)) hg'
  rw [map_sum, map_zero, Finset.sum_eq_single a0] at h1
  · rw [w401993 y D hD _ _ (hc a0) _ (List.nodup_finRange r)] at h1
    have hM : w887268 y (fun j => if j ∈ List.finRange r then (a0 j).1 - (a0 j).1 else (a0 j).1) = 1 := by
      simp [w887268]
    rw [hM, mul_one] at h1
    have hP : (((List.finRange r).map fun i => (a0 i).1.descFactorial (a0 i).1).prod : κ) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff κ p, hp.prime.dvd_prod_iff]
      rintro ⟨m, hm, hdvd⟩
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
      rw [Nat.descFactorial_self, hp.dvd_factorial] at hdvd
      exact absurd (a0 i).2 (not_lt.mpr hdvd)
    have := (mul_eq_zero.mp h1).resolve_right hP
    exact ha0 (Subtype.ext (by simpa using this))
  · intro a _ ha
    rw [w401993 y D hD _ _ (hc a) _ (List.nodup_finRange r)]
    by_cases hlt : ∃ i, (a i).1 < (a0 i).1
    · obtain ⟨i, hi⟩ := hlt
      have h0 : ((List.finRange r).map fun j => (a j).1.descFactorial (a0 j).1).prod = 0 :=
        List.prod_eq_zero (List.mem_map.mpr ⟨i, List.mem_finRange i,
          Nat.descFactorial_eq_zero_iff_lt.mpr hi⟩)
      rw [h0]; simp
    · push_neg at hlt
      have hga : g a = 0 := by
        by_contra hga
        have hle := hmax a (by simp [hga])
        obtain ⟨i, hi⟩ : ∃ i, (a0 i).1 < (a i).1 := by
          by_contra h
          push_neg at h
          exact ha (funext fun i => Fin.ext (le_antisymm (h i) (hlt i)))
        have hlt' : ∑ j, (a0 j).1 < ∑ j, (a j).1 :=
          Finset.sum_lt_sum (fun j _ => hlt j) ⟨i, Finset.mem_univ _, hi⟩
        exact absurd hle (not_le.mpr hlt')
      simp [hga]
  · intro h; exact absurd (Finset.mem_univ a0) h

end w683780


section w080624
variable {κ : Type} [Field κ]

structure w028605 (κ : Type) [Field κ] where
  L : Subfield κ
  d : κ → κ

instance w814825 : Preorder (w028605 κ) where
  le P Q := P.L ≤ Q.L ∧ ∀ a ∈ P.L, P.d a = Q.d a
  le_refl P := ⟨le_rfl, fun _ _ => rfl⟩
  le_trans P Q R h1 h2 := ⟨h1.1.trans h2.1, fun a ha => (h1.2 a ha).trans (h2.2 a (h1.1 ha))⟩

theorem w334535 {P Q : w028605 κ} : P ≤ Q ↔ P.L ≤ Q.L ∧ ∀ a ∈ P.L, P.d a = Q.d a := Iff.rfl

def w520750 (F : Subfield κ) (P : w028605 κ) : Prop :=
  F ≤ P.L ∧ (∀ a ∈ F, P.d a = 0) ∧
    ∀ a ∈ P.L, ∀ b ∈ P.L, P.d (a + b) = P.d a + P.d b ∧ P.d (a * b) = a * P.d b + b * P.d a

theorem w467399 (F : Subfield κ) (c : Set (w028605 κ)) (hcs : c ⊆ {P | w520750 F P})
    (hc : IsChain (· ≤ ·) c) (w253539 : w028605 κ) (hy : w253539 ∈ c) :
    ∃ ub ∈ {P | w520750 F P}, ∀ z ∈ c, z ≤ ub := by
  classical
  haveI : Nonempty c := ⟨⟨w253539, hy⟩⟩
  have two : ∀ P ∈ c, ∀ Q ∈ c, ∃ R ∈ c, P ≤ R ∧ Q ≤ R := by
    intro P hP Q hQ
    rcases eq_or_ne P Q with h | h
    · exact ⟨P, hP, le_rfl, h ▸ le_rfl⟩
    · rcases hc hP hQ h with h1 | h1
      · exact ⟨Q, hQ, h1, le_rfl⟩
      · exact ⟨P, hP, le_rfl, h1⟩
  have hdir : Directed (· ≤ ·) (fun P : c => P.1.L) := by
    intro P Q
    obtain ⟨R, hR, hPR, hQR⟩ := two P.1 P.2 Q.1 Q.2
    exact ⟨⟨R, hR⟩, hPR.1, hQR.1⟩
  have w544183 : ∀ a, a ∈ (⨆ P : c, P.1.L) ↔ ∃ P ∈ c, a ∈ P.L := by
    intro a
    rw [Subfield.mem_iSup_of_directed hdir]
    exact ⟨fun ⟨P, h⟩ => ⟨P.1, P.2, h⟩, fun ⟨P, hP, h⟩ => ⟨⟨P, hP⟩, h⟩⟩
  let d : κ → κ := fun a => if h : ∃ P ∈ c, a ∈ P.L then (Classical.choose h).d a else 0
  have hd : ∀ P ∈ c, ∀ a ∈ P.L, d a = P.d a := by
    intro P hP a ha
    have h : ∃ P ∈ c, a ∈ P.L := ⟨P, hP, ha⟩
    simp only [d, dif_pos h]
    obtain ⟨hQ, w468052⟩ := Classical.choose_spec h
    obtain ⟨R, _, hPR, hQR⟩ := two P hP _ hQ
    rw [hQR.2 a w468052, hPR.2 a ha]
  refine ⟨⟨⨆ P : c, P.1.L, d⟩, ⟨?_, ?_, ?_⟩, fun P hP => w334535.mpr ⟨?_, ?_⟩⟩
  · exact (hcs hy).1.trans (fun a ha => (w544183 a).2 ⟨w253539, hy, ha⟩)
  · intro a ha
    show d a = 0
    rw [hd w253539 hy a ((hcs hy).1 ha)]
    exact (hcs hy).2.1 a ha
  · intro a ha b hb
    obtain ⟨P, hP, w745873⟩ := (w544183 a).1 ha
    obtain ⟨Q, hQ, w959584⟩ := (w544183 b).1 hb
    obtain ⟨R, hR, hPR, hQR⟩ := two P hP Q hQ
    have ha' := hPR.1 w745873
    have hb' := hQR.1 w959584
    obtain ⟨h1, h2⟩ := (hcs hR).2.2 a ha' b hb'
    show d (a + b) = d a + d b ∧ d (a * b) = a * d b + b * d a
    rw [hd R hR _ (R.L.add_mem ha' hb'), hd R hR _ (R.L.mul_mem ha' hb'), hd R hR a ha',
      hd R hR b hb']
    exact ⟨h1, h2⟩
  · exact fun a ha => (w544183 a).2 ⟨P, hP, ha⟩
  · intro a ha
    exact (hd P hP a ha).symm

end w080624


section w331476
variable {κ : Type} [Field κ] {p : ℕ} [Fact p.Prime] [CharP κ p]

def w691800 (F : Subfield κ) (P : w028605 κ) (hP : w520750 F P) : P.L →+* TrivSqZeroExt κ κ where
  toFun a := TrivSqZeroExt.inl (a : κ) + TrivSqZeroExt.inr (P.d a)
  map_one' := by
    have h := hP.2.1 1 F.one_mem
    ext
    · simp
    · simp [h]
  map_mul' a b := by
    have h := (hP.2.2 a a.2 b b.2).2
    ext
    · simp
    · simp only [Subfield.coe_mul, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
        TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
        h, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, zero_add, add_zero]
      ring
  map_zero' := by
    have h := hP.2.1 0 F.zero_mem
    ext
    · simp
    · simp [h]
  map_add' a b := by
    have h := (hP.2.2 a a.2 b b.2).1
    ext
    · simp
    · simp [h]

theorem w346796 (F : Subfield κ) (P : w028605 κ) (hP : w520750 F P) (a : P.L) :
    (w691800 F P hP a).fst = a := by simp [w691800]

theorem w164759 (F : Subfield κ) (P : w028605 κ) (hP : w520750 F P) (a : P.L) :
    (w691800 F P hP a).snd = P.d a := by simp [w691800]

theorem w510235 (F : Subfield κ) (hF : ∀ a : κ, a ^ p ∈ F) (P : w028605 κ) (hP : w520750 F P)
    (z v : κ) (hz : z ∉ P.L) : ∃ Q : w028605 κ, w520750 F Q ∧ P ≤ Q ∧ z ∈ Q.L ∧ Q.d z = v := by
  classical
  have hp : p.Prime := Fact.out
  let φ := w691800 F P hP
  have w042980 : z ^ p ∈ P.L := hP.1 (hF z)
  let w067778 : P.L := ⟨z ^ p, w042980⟩
  have hirr : Irreducible (Polynomial.X ^ p - Polynomial.C w067778) := by
    refine X_pow_sub_C_irreducible_of_prime hp fun b hb => hz ?_
    have h1 : (b : κ) ^ p = z ^ p := by
      have h3 := congrArg (fun t : P.L => (t : κ)) hb
      simpa using h3
    have h2 : (b : κ) = z := frobenius_inj κ p h1
    exact h2 ▸ b.2
  have w295639 : (Polynomial.X ^ p - Polynomial.C w067778).Monic :=
    Polynomial.monic_X_pow_sub_C _ hp.ne_zero
  have w372025 : Polynomial.aeval z (Polynomial.X ^ p - Polynomial.C w067778) = 0 := by
    first | (simp [w067778]; done) | (simp [w067778]; exact sub_self _)
  have hzi : IsIntegral P.L z := ⟨_, w295639, by rwa [Polynomial.aeval_def] at w372025⟩
  have w159613 : minpoly P.L z = Polynomial.X ^ p - Polynomial.C w067778 :=
    (minpoly.eq_of_irreducible_of_monic hirr w372025 w295639).symm
  let w : TrivSqZeroExt κ κ := (z, v)
  have hw : (minpoly P.L z).eval₂ φ w = 0 := by
    rw [w159613, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero]
    refine TrivSqZeroExt.ext ?_ ?_
    · rw [TrivSqZeroExt.fst_pow, w346796]; rfl
    · rw [TrivSqZeroExt.snd_pow, w164759]
      show (p • (z ^ p.pred • v)) = P.d (z ^ p)
      rw [hP.2.1 _ (hF z), nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]
  let e := IntermediateField.adjoinRootEquivAdjoin P.L hzi
  let ψ : IntermediateField.adjoin P.L {z} →+* TrivSqZeroExt κ κ :=
    (AdjoinRoot.lift φ w hw).comp e.symm.toAlgHom.toRingHom
  have H : (TrivSqZeroExt.fstHom κ κ κ).toRingHom.comp (AdjoinRoot.lift φ w hw) =
      (IntermediateField.adjoin P.L {z}).val.toRingHom.comp e.toAlgHom.toRingHom := by
    refine AdjoinRoot.ringHom_ext (RingHom.ext fun a => ?_) ?_
    · show (AdjoinRoot.lift φ w hw (AdjoinRoot.of _ a)).fst = ((e (AdjoinRoot.of _ a) : _) : κ)
      rw [AdjoinRoot.lift_of, ← AdjoinRoot.algebraMap_eq, AlgEquiv.commutes, w346796]
      rfl
    · show (AdjoinRoot.lift φ w hw (AdjoinRoot.root _)).fst = ((e (AdjoinRoot.root _) : _) : κ)
      rw [AdjoinRoot.lift_root, IntermediateField.adjoinRootEquivAdjoin_apply_root]
      rfl
  have hfst : ∀ t : IntermediateField.adjoin P.L {z}, (ψ t).fst = t := by
    intro t
    have h4 := congrArg (fun f => f (e.symm t)) H
    simp only [RingHom.comp_apply] at h4
    show (AdjoinRoot.lift φ w hw (e.symm t)).fst = t
    refine h4.trans ?_
    show ((e (e.symm t) : _) : κ) = t
    rw [AlgEquiv.apply_symm_apply]
  have hK : ∀ a : P.L, ψ (algebraMap P.L (IntermediateField.adjoin P.L {z}) a) = φ a := by
    intro a
    show AdjoinRoot.lift φ w hw (e.symm (algebraMap P.L _ a)) = φ a
    rw [AlgEquiv.commutes, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]
  have hgen : ψ (IntermediateField.AdjoinSimple.gen P.L z) = w := by
    show AdjoinRoot.lift φ w hw (e.symm (IntermediateField.AdjoinSimple.gen P.L z)) = w
    rw [IntermediateField.adjoinRootEquivAdjoin_symm_apply_gen, AdjoinRoot.lift_root]
  let E := IntermediateField.adjoin P.L {z}
  have w075212 : ∀ a ∈ P.L, a ∈ E := fun a ha => E.algebraMap_mem (⟨a, ha⟩ : P.L)
  let w926911 : κ → κ := fun a => if h : a ∈ E then (ψ ⟨a, h⟩).snd else 0
  have w049608 : ∀ a (h : a ∈ E), w926911 a = (ψ ⟨a, h⟩).snd := fun a h => by simp only [w926911, dif_pos h]
  have w041014 : ∀ a ∈ P.L, w926911 a = P.d a := by
    intro a ha
    rw [w049608 a (w075212 a ha)]
    have h5 : (⟨a, w075212 a ha⟩ : E) = algebraMap P.L E ⟨a, ha⟩ := Subtype.ext rfl
    rw [h5, hK, w164759]
  refine ⟨⟨E.toSubfield, w926911⟩, ⟨?_, ?_, ?_⟩,
    w334535.mpr ⟨fun a ha => w075212 a ha, fun a ha => (w041014 a ha).symm⟩,
    IntermediateField.mem_adjoin_simple_self P.L z, ?_⟩
  · exact fun a ha => w075212 a (hP.1 ha)
  · intro a ha
    show w926911 a = 0
    rw [w041014 a (hP.1 ha)]
    exact hP.2.1 a ha
  · intro a ha b hb
    show w926911 (a + b) = w926911 a + w926911 b ∧ w926911 (a * b) = a * w926911 b + b * w926911 a
    have ha' : a ∈ E := ha
    have hb' : b ∈ E := hb
    rw [w049608 a ha', w049608 b hb', w049608 _ (E.add_mem ha' hb'), w049608 _ (E.mul_mem ha' hb')]
    have e1 : (⟨a + b, E.add_mem ha' hb'⟩ : E) = ⟨a, ha'⟩ + ⟨b, hb'⟩ := rfl
    have e2 : (⟨a * b, E.mul_mem ha' hb'⟩ : E) = ⟨a, ha'⟩ * ⟨b, hb'⟩ := rfl
    rw [e1, e2, map_add, map_mul, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mul, hfst, hfst,
      smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    exact ⟨rfl, by ring⟩
  · show w926911 z = v
    rw [w049608 z (IntermediateField.mem_adjoin_simple_self P.L z)]
    have w911673 : (⟨z, IntermediateField.mem_adjoin_simple_self P.L z⟩ : E) =
        IntermediateField.AdjoinSimple.gen P.L z := rfl
    rw [w911673, hgen]
    rfl

end w331476


section w771294
variable {κ : Type} [Field κ] {p : ℕ} [Fact p.Prime] [CharP κ p]

theorem w815557 (x : κ) (hx : x ∉ (frobenius κ p).fieldRange) :
    ∃ E : Derivation ℤ κ κ, E x = 1 := by
  classical
  have hF : ∀ a : κ, a ^ p ∈ (frobenius κ p).fieldRange := fun a => RingHom.mem_fieldRange.mpr ⟨a, rfl⟩
  let P0 : w028605 κ := ⟨(frobenius κ p).fieldRange, fun _ => 0⟩
  have hP0 : w520750 (frobenius κ p).fieldRange P0 :=
    ⟨le_rfl, fun _ _ => rfl, fun a _ b _ => ⟨by simp [P0], by simp [P0]⟩⟩
  obtain ⟨w828684, w307765, -, w985634, hdx⟩ := w510235 (p := p) _ hF P0 hP0 x 1 hx
  obtain ⟨m, w544475, hmax⟩ := zorn_le_nonempty₀ {P : w028605 κ | w520750 (frobenius κ p).fieldRange P}
    (fun c hcs hc y hy => w467399 _ c hcs hc y hy) w828684 w307765
  have hm : w520750 (frobenius κ p).fieldRange m := hmax.1
  have htop : ∀ a, a ∈ m.L := by
    intro a
    by_contra ha
    obtain ⟨Q, hQ, w710219, w468052, -⟩ := w510235 (p := p) _ hF m hm a 0 ha
    exact ha ((w334535.mp (hmax.2 hQ w710219)).1 w468052)
  let f : κ →+ κ := AddMonoidHom.mk' m.d (fun a b => (hm.2.2 a (htop a) b (htop b)).1)
  refine ⟨Derivation.mk' f.toIntLinearMap (fun a b => ?_), ?_⟩
  · show m.d (a * b) = a • m.d b + b • m.d a
    rw [(hm.2.2 a (htop a) b (htop b)).2, smul_eq_mul, smul_eq_mul]
  · show m.d x = 1
    rw [← (w334535.mp w544475).2 x w985634, hdx]

theorem w081902 (x : κ) (h : ∀ E : Derivation ℤ κ κ, E x = 0) : ∃ x', x = x' ^ p := by
  by_cases hx : x ∈ (frobenius κ p).fieldRange
  · obtain ⟨x', hx'⟩ := RingHom.mem_fieldRange.mp hx
    exact ⟨x', hx'.symm⟩
  · obtain ⟨E, hE⟩ := w815557 (p := p) x hx
    rw [h E] at hE
    exact absurd hE zero_ne_one

theorem w478437 {ι : Type} (s : Finset ι) (g : ι → Derivation ℤ κ κ) (a : κ) :
    (∑ i ∈ s, g i) a = ∑ i ∈ s, g i a := by
  have h1 : (∑ i ∈ s, g i) a = ((∑ i ∈ s, g i : Derivation ℤ κ κ) : κ →ₗ[ℤ] κ) a := rfl
  rw [h1, Derivation.coe_sum_linearMap, LinearMap.sum_apply]
  rfl

theorem w721061 {r : ℕ} (y : Fin r → κ) (D : Fin r → Derivation ℤ κ κ)
    (hD : (Matrix.of fun i b => D i (y b)) = 1)
    (w264725 : ∀ δ : Derivation ℤ κ κ, (∀ b, δ (y b) = 0) → δ = 0) (x : κ) (hx : ∀ i, D i x = 0) :
    ∃ x', x = x' ^ p := by
  refine w081902 x fun E => ?_
  have hδ := w264725 (E - ∑ b, E (y b) • D b) fun c => by
    rw [Derivation.sub_apply, w478437]
    simp [Derivation.smul_apply, w821962 y D hD]
  have h7 : (E - ∑ b, E (y b) • D b) x = 0 := by rw [hδ]; rfl
  rw [Derivation.sub_apply, w478437] at h7
  simpa [Derivation.smul_apply, hx] using h7

theorem w004294 : w606014 := by
  intro κ _ p _ _ r y D hD
  exact ⟨w428165 y D hD, fun w264725 x hx => w721061 y D hD w264725 x hx⟩

end w771294

end w581521.v169275
