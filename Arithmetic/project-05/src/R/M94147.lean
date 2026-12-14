import Mathlib
import R.M25534
import R.M09965
import R.M86799
import R.M86160
import R.M73645
import R.M97060
import R.M42499
import R.M90830
import R.M29553
import R.M62299
import R.M17658
import R.M04777
import R.M27649

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

private theorem w156988 {R : Type*} [CommRing R] (g h : R)
    (hcan : ∀ (n : ℕ) (z : R), h * z ∈ Ideal.span ({g ^ n} : Set R) →
      z ∈ Ideal.span ({g ^ n} : Set R)) (n m : ℕ) :
    ∀ z : R, h ^ m * z ∈ Ideal.span ({g ^ n} : Set R) → z ∈ Ideal.span ({g ^ n} : Set R) := by
  induction m with
  | zero =>
      intro z hz
      simpa using hz
  | succ m ih =>
      intro z hz
      refine ih z (hcan n (h ^ m * z) ?_)
      have hmul : h * (h ^ m * z) = h ^ (m + 1) * z := by ring
      rw [hmul]
      exact hz

private theorem w887391 {R : Type*} [CommRing R] {ι : Type*}
    (f : ι → R) (a : ι → ℕ) :
    ∀ (L : List ι), L.Nodup →
      (∀ i ∈ L, ∀ j ∈ L, i ≠ j → ∀ (n : ℕ) (z : R),
        f j * z ∈ Ideal.span ({f i ^ n} : Set R) → z ∈ Ideal.span ({f i ^ n} : Set R)) →
      ∀ x : R, (∀ i ∈ L, x ∈ Ideal.span ({f i ^ a i} : Set R)) →
        x ∈ Ideal.span ({(L.map (fun i => f i ^ a i)).prod} : Set R) := by
  intro L
  induction L with
  | nil =>
      intro _ _ x _
      rw [List.map_nil, List.prod_nil]
      exact Ideal.mem_span_singleton.mpr (one_dvd x)
  | cons i L ih =>
      intro hL w651705 x hx
      have w828283 : i ∉ L := (List.nodup_cons.mp hL).1
      have hL' : L.Nodup := (List.nodup_cons.mp hL).2
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp (hx i (List.mem_cons.mpr (Or.inl rfl)))
      have hy' : ∀ j ∈ L, y ∈ Ideal.span ({f j ^ a j} : Set R) := by
        intro j hj
        have hji : j ≠ i := by
          rintro rfl
          exact w828283 hj
        have hxj : x ∈ Ideal.span ({f j ^ a j} : Set R) :=
          hx j (List.mem_cons.mpr (Or.inr hj))
        rw [hy] at hxj
        exact w156988 (f j) (f i)
          (w651705 j (List.mem_cons.mpr (Or.inr hj)) i (List.mem_cons.mpr (Or.inl rfl)) hji)
          (a j) (a i) y hxj
      have w110319 := ih hL'
        (fun p hp q hq hpq => w651705 p (List.mem_cons.mpr (Or.inr hp)) q
          (List.mem_cons.mpr (Or.inr hq)) hpq) y hy'
      have hdvd : (L.map (fun i => f i ^ a i)).prod ∣ y := Ideal.mem_span_singleton.mp w110319
      have w956047 : f i ^ a i * (L.map (fun i => f i ^ a i)).prod ∣ x := by
        rw [hy]
        exact mul_dvd_mul_left _ hdvd
      simp only [List.map_cons, List.prod_cons]
      exact Ideal.mem_span_singleton.mpr w956047

theorem w400969 {R : Type*} [CommRing R] {ι : Type*} (f : ι → R)
    (a : ι → ℕ) (L : List ι) (hL : L.Nodup)
    (w651705 : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → ∀ (n : ℕ) (z : R),
      f j * z ∈ Ideal.span ({f i ^ n} : Set R) → z ∈ Ideal.span ({f i ^ n} : Set R))
    (x : R) (hx : ∀ i ∈ L, x ∈ Ideal.span ({f i ^ a i} : Set R)) :
    x ∈ Ideal.span ({(L.map (fun i => f i ^ a i)).prod} : Set R) :=
  w887391 f a L hL w651705 x hx

variable {X : Scheme.{u}}

theorem w458644 (x : X) : w787969 (1 : X.IdealSheafData) x = ⊤ := by
  have h := w826513 (1 : X.IdealSheafData) (⊤ : X.IdealSheafData) x
  rw [one_mul, w708317] at h
  refine le_antisymm le_top ?_
  rw [h]
  exact Ideal.mul_le.mpr (fun r hr s _ => Ideal.mul_mem_right s _ hr)

theorem w745693 (L : List X.IdealSheafData) (x : X) :
    w787969 L.prod x = (L.map (fun I => w787969 I x)).prod := by
  induction L with
  | nil =>
      rw [List.prod_nil, List.map_nil, List.prod_nil, w458644 x, Ideal.one_eq_top]
  | cons J L ih =>
      rw [List.prod_cons, w826513, ih, List.map_cons, List.prod_cons]

variable {k : Type u} [Field k]

@[reducible]
def w444916 (p : X ⟶ Spec (CommRingCat.of k)) (D : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : w624375 p U n),
    w360251 D U = ⊤ ∨ ∃ j : Fin n, w360251 D U = c.w230504 {j}

theorem w262264 (p : X ⟶ Spec (CommRingCat.of k))
    (E : List X.IdealSheafData) (hE : w059955 p E) (D : X.IdealSheafData) (hD : D ∈ E) :
    w444916 p D := by
  obtain ⟨i, hi, w467582⟩ := List.getElem_of_mem hD
  obtain ⟨-, hpos⟩ := (w992416 p E).mp hE
  intro x
  obtain ⟨U, hxU, m, c, a, -, hnone, hsome⟩ := w914489.w196662 (hpos x)
  refine ⟨U, hxU, m, c, ?_⟩
  cases hai : a i with
  | none =>
      left
      have h := hnone i hi hai
      rwa [w467582] at h
  | some t =>
      right
      refine ⟨t, ?_⟩
      have h := hsome i hi t hai
      rwa [w467582] at h

def w039802 (I : X.IdealSheafData) {C : Set X} (hC : IsIrreducible C) : ℕ :=
  (w900427 I hC.genericPoint).toNat

theorem w073747 (I : X.IdealSheafData) {C : Set X} (hC : IsIrreducible C) :
    w039802 I hC = (w900427 I hC.genericPoint).toNat := rfl

theorem w000354 [IsLocallyNoetherian X] {D I : X.IdealSheafData} {C : Set X}
    (hC : w504665 D C) (hI : w378854 I) :
    (w039802 I hC.isIrreducible : ℕ∞) = w900427 I hC.isIrreducible.genericPoint := by
  have h : w900427 I hC.isIrreducible.genericPoint ≠ ⊤ :=
    hC.w781598 I hI
  rw [w073747, ENat.natCast_toNat h]

def w934762 (I D : X.IdealSheafData) (C : Set X) : X.IdealSheafData :=
  letI : Decidable (w504665 D C) := Classical.propDecidable _
  if h : w504665 D C then
    Scheme.IdealSheafData.vanishingIdeal (⟨C, h.v468056⟩ : TopologicalSpace.Closeds ↥X) ^
      w039802 I h.isIrreducible
  else ⊤

theorem w063312 (I D : X.IdealSheafData) {C : Set X}
    (h : ¬ w504665 D C) : w934762 I D C = ⊤ :=
  @dif_neg (w504665 D C) (Classical.propDecidable (w504665 D C)) h
    X.IdealSheafData _ _

theorem w737062 (I D : X.IdealSheafData) {C : Set X}
    (h : w504665 D C) :
    w934762 I D C =
      Scheme.IdealSheafData.vanishingIdeal (⟨C, h.v468056⟩ : TopologicalSpace.Closeds ↥X) ^
        w039802 I h.isIrreducible := by
  unfold w934762
  exact dif_pos h

theorem w378148 (I D : X.IdealSheafData) (C : Set X) {x : X}
    (hx : x ∉ C) : w787969 (w934762 I D C) x = ⊤ := by
  by_cases hC : w504665 D C
  · have htop : w787969 (Scheme.IdealSheafData.vanishingIdeal
        (⟨C, hC.v468056⟩ : TopologicalSpace.Closeds ↥X)) x = ⊤ := by
      by_contra h
      have hmem : x ∈ ((Scheme.IdealSheafData.vanishingIdeal
          (⟨C, hC.v468056⟩ : TopologicalSpace.Closeds ↥X)).support : Set ↥X) :=
        (w784718 _ x).mpr h
      rw [Scheme.IdealSheafData.coe_support_vanishingIdeal] at hmem
      exact hx hmem
    rw [w737062 I D hC, w519673, htop, ← Ideal.one_eq_top,
      one_pow]
  · rw [w063312 I D hC, w708317]

theorem w591964 [TopologicalSpace.NoetherianSpace ↥X]
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) {D : X.IdealSheafData}
    (hD : w444916 p D) {C : Set X} (hC : w504665 D C) {x : X}
    (hx : x ∈ C) :
    w787969 (w934762 I D C) x =
      w787969 D x ^ w039802 I hC.isIrreducible := by
  rw [w737062 I D hC, w519673,
    hC.w161434 p hD x hx]

def w791762 [TopologicalSpace.NoetherianSpace ↥X] (D : X.IdealSheafData) :
    Finset (Set X) :=
  (w263044 D).toFinset

def w715207 [TopologicalSpace.NoetherianSpace ↥X] (I D : X.IdealSheafData) :
    X.IdealSheafData :=
  (w791762 D).inf (fun C => w934762 I D C)

theorem w314406 [TopologicalSpace.NoetherianSpace ↥X] (I D : X.IdealSheafData) :
    w715207 I D = (w791762 D).inf (fun C => w934762 I D C) := rfl

private theorem w733463 (a b : X.IdealSheafData) : a * b ≤ a := by
  rw [w199821]
  intro x
  rw [w826513]
  exact Ideal.mul_le.mpr fun r hr s _ => Ideal.mul_mem_right s _ hr

private theorem w145700 (a b : X.IdealSheafData) : a * b ≤ b := by
  rw [w199821]
  intro x
  rw [w826513]
  exact Ideal.mul_le.mpr fun r _ s hs => Ideal.mul_mem_left _ r hs

private theorem w055799 (a b : X.IdealSheafData) (x : X)
    (ha : w787969 a x = ⊤) (hb : w787969 b x = ⊤) :
    w787969 (a ⊓ b) x = ⊤ := by
  refine le_antisymm le_top ?_
  have hmono := w249284
    (le_inf (w733463 a b) (w145700 a b)) x
  rw [w826513, ha, hb] at hmono
  have htop : (⊤ : Ideal (X.presheaf.stalk x)) * ⊤ = ⊤ := by
    rw [← Ideal.one_eq_top, one_mul]
  rwa [htop] at hmono

private theorem w024944 {β : Type u} (f : β → X.IdealSheafData) (x : X)
    (s : Finset β) : (∀ b ∈ s, w787969 (f b) x = ⊤) → w787969 (s.inf f) x = ⊤ := by
  classical
  refine Finset.induction_on s ?_ ?_
  · intro _
    rw [Finset.inf_empty]
    exact w708317 x
  · intro a t ha ih hs
    rw [Finset.inf_insert]
    exact w055799 _ _ x (hs a (Finset.mem_insert_self a t))
      (ih fun b hb => hs b (Finset.mem_insert_of_mem hb))

theorem w089911 [TopologicalSpace.NoetherianSpace ↥X]
    (I D : X.IdealSheafData) {x : X} (hx : x ∉ (D.support : Set X)) :
    w787969 (w715207 I D) x = ⊤ := by
  rw [w314406]
  refine w024944 (fun C => w934762 I D C) x
    (w791762 D) ?_
  intro C hC
  have w485066 : w504665 D C :=
    (Set.Finite.mem_toFinset (w263044 D)).mp hC
  exact w378148 I D C (fun hxC => hx (w485066.w291311 hxC))

private theorem w763549 :
    ∀ (L : List X.IdealSheafData) (a : X.IdealSheafData), a ∈ L → L.prod ≤ a := by
  intro L
  induction L with
  | nil =>
      intro a ha
      simp at ha
  | cons b L ih =>
      intro a ha
      rw [List.prod_cons]
      rcases List.mem_cons.mp ha with h | h
      · rw [h]
        exact w733463 _ _
      · exact le_trans (w145700 _ _) (ih a h)

private theorem w276065 {α : Type*} {M : Type*} [CommMonoid M]
    (g : α → M) (L : List α) (h : ∀ b ∈ L, g b = 1) : (L.map g).prod = 1 :=
  List.prod_eq_one fun x hx => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact h a ha

private theorem w195032 {α : Type*} {M : Type*} [CommMonoid M]
    (g : α → M) : ∀ (L : List α) (a : α), L.Nodup → a ∈ L →
      (∀ b ∈ L, b ≠ a → g b = 1) → (L.map g).prod = g a := by
  intro L
  induction L with
  | nil =>
      intro a _ ha _
      simp at ha
  | cons b L ih =>
      intro a hnd ha w313712
      rw [List.map_cons, List.prod_cons]
      rcases List.mem_cons.mp ha with h | h
      · have hL : (L.map g).prod = 1 := by
          refine w276065 g L ?_
          intro c hc
          refine w313712 c (List.mem_cons.mpr (Or.inr hc)) ?_
          intro hca
          exact absurd (show b ∈ L by rw [← h, ← hca]; exact hc) (List.nodup_cons.mp hnd).1
        rw [hL, mul_one, h]
      · have hb : g b = 1 := by
          refine w313712 b (List.mem_cons.mpr (Or.inl rfl)) ?_
          intro hba
          exact absurd (show b ∈ L by rw [hba]; exact h) (List.nodup_cons.mp hnd).1
        rw [hb, one_mul]
        exact ih a (List.nodup_cons.mp hnd).2 h
          (fun c hc => w313712 c (List.mem_cons.mpr (Or.inr hc)))

theorem w064679 [TopologicalSpace.NoetherianSpace ↥X]
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) {D : X.IdealSheafData}
    (hD : w444916 p D) {C : Set X} (hC : w504665 D C) {x : X}
    (hx : x ∈ C) :
    w787969 (w715207 I D) x = w787969 D x ^ w039802 I hC.isIrreducible := by
  classical
  have w152006 : ∀ C' : Set X, C' ∈ w791762 D ↔ w504665 D C' := by
    intro C'
    simp only [w791762, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have hCS : C ∈ w791762 D := (w152006 C).mpr hC
  have w875137 : w787969 (w934762 I D C) x
      = w787969 D x ^ w039802 I hC.isIrreducible :=
    w591964 p I hD hC hx
  refine le_antisymm ?_ ?_
  · have h1 : w715207 I D ≤ w934762 I D C := by
      rw [w314406]
      exact Finset.inf_le hCS
    have h2 := w249284 h1 x
    rwa [w875137] at h2
  · have hle : ((w791762 D).toList.map (fun C' => w934762 I D C')).prod
        ≤ w715207 I D := by
      rw [w314406]
      refine Finset.le_inf ?_
      intro C' hC'
      exact w763549 _ (w934762 I D C')
        (List.mem_map.mpr ⟨C', Finset.mem_toList.mpr hC', rfl⟩)
    have w728137 : w787969
        ((w791762 D).toList.map (fun C' => w934762 I D C')).prod x
        = w787969 (w934762 I D C) x := by
      rw [w745693, List.map_map]
      refine w195032 (fun C' => w787969 (w934762 I D C') x)
        ((w791762 D).toList) C (Finset.nodup_toList _)
        (Finset.mem_toList.mpr hCS) ?_
      intro C' hC' w713276
      show w787969 (w934762 I D C') x = 1
      have w987736 : w504665 D C' := (w152006 C').mp (Finset.mem_toList.mp hC')
      have hdisj : Disjoint C C' := hC.v026001 w987736 p hD (Ne.symm w713276)
      have w298559 : x ∉ C' := Set.disjoint_left.mp hdisj hx
      rw [w378148 I D C' w298559, Ideal.one_eq_top]
    have h3 := w249284 hle x
    rw [w728137, w875137] at h3
    exact h3

def w425710 [TopologicalSpace.NoetherianSpace ↥X] (E : List X.IdealSheafData)
    (I : X.IdealSheafData) : X.IdealSheafData :=
  (E.map (fun D => w715207 I D)).prod

theorem w255431 [TopologicalSpace.NoetherianSpace ↥X] (E : List X.IdealSheafData)
    (I : X.IdealSheafData) :
    w425710 E I = (E.map (fun D => w715207 I D)).prod := rfl

theorem w190834 [TopologicalSpace.NoetherianSpace ↥X]
    (E : List X.IdealSheafData) (I : X.IdealSheafData) (x : X) :
    w787969 (w425710 E I) x =
      (E.map (fun D => w787969 (w715207 I D) x)).prod := by
  have h : w425710 E I = (E.map (fun D => w715207 I D)).prod := rfl
  rw [h, w745693, List.map_map]
  rfl

private theorem w065127 (I J : X.IdealSheafData) (W : X.affineOpens) :
    (I * J).ideal W = I.ideal W * J.ideal W := rfl

private theorem w997759 (W : X.affineOpens) :
    (⊤ : X.IdealSheafData).ideal W = ⊤ :=
  (Ideal.eq_top_iff_one _).mpr (by simp)

private theorem w451087 (W : X.affineOpens) :
    (1 : X.IdealSheafData).ideal W = 1 := by
  rw [Ideal.one_eq_top]
  exact w997759 W

private theorem w342479 (J : X.IdealSheafData) (n : ℕ)
    (W : X.affineOpens) : (J ^ n).ideal W = J.ideal W ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact w451087 W
  | succ n ih => rw [pow_succ, pow_succ, w065127, ih]

private theorem w157192 (L : List X.IdealSheafData) (W : X.affineOpens) :
    L.prod.ideal W = (L.map (fun J => J.ideal W)).prod := by
  induction L with
  | nil => rw [List.prod_nil, List.map_nil, List.prod_nil]; exact w451087 W
  | cons J L ih =>
      rw [List.prod_cons, List.map_cons, List.prod_cons, w065127, ih]

private theorem w384988 (C : Set X) (w746262 : IsClosed C) (W : X.affineOpens)
    (h : ∀ y : X, y ∈ (W : X.Opens) → y ∉ C) :
    (Scheme.IdealSheafData.vanishingIdeal
      (⟨C, w746262⟩ : TopologicalSpace.Closeds ↥X)).ideal W = ⊤ := by
  refine (Ideal.eq_top_iff_one _).mpr ?_
  rw [Scheme.IdealSheafData.vanishingIdeal_ideal, PrimeSpectrum.mem_vanishingIdeal]
  intro q hq
  have w075690 : (W.2.fromSpec).base q ∈ C := hq
  have w992234 : (W.2.fromSpec).base q ∈ ((W : X.Opens) : Set ↥X) := by
    rw [← AlgebraicGeometry.IsAffineOpen.range_fromSpec W.2]
    exact Set.mem_range_self q
  have hmem : (W.2.fromSpec).base q ∈ (W : X.Opens) := w992234
  exact absurd w075690 (h _ hmem)

private theorem w267984 (I D : X.IdealSheafData) (C : Set X)
    (W : X.affineOpens) (h : ∀ y : X, y ∈ (W : X.Opens) → y ∉ C) :
    (w934762 I D C).ideal W = ⊤ := by
  by_cases hC : w504665 D C
  · rw [w737062 I D hC, w342479,
      w384988 C hC.v468056 W h, ← Ideal.one_eq_top, one_pow]
  · rw [w063312 I D hC]
    exact w997759 W

private theorem w031530 [TopologicalSpace.NoetherianSpace ↥X]
    (p : X ⟶ Spec (CommRingCat.of k)) (I D : X.IdealSheafData)
    (hD : w444916 p D) (x : X) :
    ∃ Ω : X.Opens, x ∈ Ω ∧ ∀ W : X.affineOpens, (W : X.Opens) ≤ Ω →
      ∃ g ∈ nonZeroDivisors Γ(X, (W : X.Opens)),
        (w715207 I D).ideal W = Ideal.span {g} := by
  classical
  have w152006 : ∀ C' : Set X, C' ∈ w791762 D ↔ w504665 D C' := by
    intro C'
    simp only [w791762, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have w923905 : ∀ W : X.affineOpens,
      (((w791762 D).toList.map (fun C => w934762 I D C)).prod).ideal W
        ≤ (w715207 I D).ideal W := by
    intro W
    have hle : ((w791762 D).toList.map (fun C => w934762 I D C)).prod
        ≤ w715207 I D := by
      rw [w314406]
      refine Finset.le_inf ?_
      intro C' hC'
      exact w763549 _ (w934762 I D C')
        (List.mem_map.mpr ⟨C', Finset.mem_toList.mpr hC', rfl⟩)
    exact hle W
  by_cases hx : ∃ C ∈ w791762 D, x ∈ C
  · obtain ⟨C₀, w276361, w641480⟩ := hx
    have hC₀ : w504665 D C₀ := (w152006 C₀).mp w276361
    obtain ⟨V, hV, hxV, n, c, j, w149565, w399546, -, w763468, -⟩ :=
      hC₀.w823427 p hD x w641480
    refine ⟨V, hxV, ?_⟩
    intro W hWV
    refine ⟨(c.v243971 hWV).v724479 j ^ w039802 I hC₀.isIrreducible,
      pow_mem (w224341 W.2 (c.v243971 hWV) j) _, ?_⟩
    have hres : w360251 D (W : X.Opens) = (c.v243971 hWV).w230504 {j} :=
      w575961 hWV c D {j} w149565
    have w102958 : D.ideal W = Ideal.span {(c.v243971 hWV).v724479 j} := by
      have h1 := w624375.w301477 (c.v243971 hWV) W.2 D {j} hres
      simpa using h1
    have w751774 : (w934762 I D C₀).ideal W
        = Ideal.span {(c.v243971 hWV).v724479 j ^ w039802 I hC₀.isIrreducible} := by
      rw [w737062 I D hC₀, w342479,
        w763468 W hWV, w102958, Ideal.span_singleton_pow]
    have w077111 : ∀ C : Set X, C ∈ (w791762 D).toList → C ≠ C₀ →
        (w934762 I D C).ideal W = ⊤ := by
      intro C w485066 w713276
      have w968920 : w504665 D C := (w152006 C).mp (Finset.mem_toList.mp w485066)
      refine w267984 I D C W ?_
      intro y hy w567796
      have hyV : y ∈ V := hWV hy
      have w492350 : y ∈ (D.support : Set X) := w968920.w291311 w567796
      have w570027 : y ∈ C₀ := w399546 y hyV w492350
      have hdisj : Disjoint C C₀ := w968920.v026001 hC₀ p hD w713276
      exact (Set.disjoint_left.mp hdisj w567796) w570027
    have w305538 : (((w791762 D).toList.map
        (fun C => w934762 I D C)).prod).ideal W = (w934762 I D C₀).ideal W := by
      rw [w157192, List.map_map]
      refine w195032 (fun C => (w934762 I D C).ideal W)
        ((w791762 D).toList) C₀ (Finset.nodup_toList _)
        (Finset.mem_toList.mpr w276361) ?_
      intro C' hC' w713276
      show (w934762 I D C').ideal W = 1
      rw [Ideal.one_eq_top]
      exact w077111 C' hC' w713276
    refine le_antisymm ?_ ?_
    · rw [← w751774]
      have hle : w715207 I D ≤ w934762 I D C₀ := by
        rw [w314406]
        exact Finset.inf_le w276361
      exact hle W
    · rw [← w751774, ← w305538]
      exact w923905 W
  · push Not at hx
    have hclosed : IsClosed (⋃ C ∈ (w791762 D : Set (Set X)), C) := by
      refine Set.Finite.isClosed_biUnion (w791762 D).finite_toSet ?_
      intro C hC
      exact ((w152006 C).mp (Finset.mem_coe.mp hC)).v468056
    refine ⟨⟨(⋃ C ∈ (w791762 D : Set (Set X)), C)ᶜ, hclosed.isOpen_compl⟩, ?_, ?_⟩
    · intro hmem
      rw [Set.mem_iUnion₂] at hmem
      obtain ⟨C, hC, hxC⟩ := hmem
      exact hx C (Finset.mem_coe.mp hC) hxC
    · intro W w432650
      refine ⟨1, one_mem _, ?_⟩
      rw [Ideal.span_singleton_one]
      have w264725 : ∀ C ∈ (w791762 D).toList,
          (w934762 I D C).ideal W = 1 := by
        intro C hC
        rw [Ideal.one_eq_top]
        refine w267984 I D C W ?_
        intro y hy w567796
        have hyS : y ∈ (⋃ C' ∈ (w791762 D : Set (Set X)), C') :=
          Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_toList.mp hC)) w567796
        exact absurd hyS (w432650 hy)
      have w379098 : (((w791762 D).toList.map
          (fun C => w934762 I D C)).prod).ideal W = ⊤ := by
        rw [w157192, List.map_map, ← Ideal.one_eq_top]
        exact w276065 (fun C => (w934762 I D C).ideal W)
          ((w791762 D).toList) w264725
      refine le_antisymm le_top ?_
      rw [← w379098]
      exact w923905 W

private theorem w161563 [TopologicalSpace.NoetherianSpace ↥X]
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (x : X) :
    ∀ L : List X.IdealSheafData, (∀ D ∈ L, w444916 p D) →
      ∃ Ω : X.Opens, x ∈ Ω ∧ ∀ W : X.affineOpens, (W : X.Opens) ≤ Ω →
        ∃ g ∈ nonZeroDivisors Γ(X, (W : X.Opens)),
          ((L.map (fun D => w715207 I D)).prod).ideal W = Ideal.span {g} := by
  intro L
  induction L with
  | nil =>
      intro _
      refine ⟨⊤, trivial, ?_⟩
      intro W _
      refine ⟨1, one_mem _, ?_⟩
      rw [List.map_nil, List.prod_nil, Ideal.span_singleton_one]
      exact w997759 W
  | cons D L ih =>
      intro hmem
      obtain ⟨Ω₁, w869260, h₁⟩ := w031530 p I D
        (hmem D (List.mem_cons.mpr (Or.inl rfl))) x
      obtain ⟨Ω₂, w087187, h₂⟩ := ih (fun D' hD' => hmem D' (List.mem_cons.mpr (Or.inr hD')))
      refine ⟨Ω₁ ⊓ Ω₂, ⟨w869260, w087187⟩, ?_⟩
      intro W hW
      obtain ⟨g₁, hg₁, he₁⟩ := h₁ W (le_trans hW inf_le_left)
      obtain ⟨g₂, hg₂, he₂⟩ := h₂ W (le_trans hW inf_le_right)
      refine ⟨g₁ * g₂, mul_mem hg₁ hg₂, ?_⟩
      rw [List.map_cons, List.prod_cons, w065127, he₁, he₂,
        Ideal.span_singleton_mul_span_singleton]

theorem w003174 [TopologicalSpace.NoetherianSpace ↥X]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) (I : X.IdealSheafData)
    (hE : w059955 p E) : w700544 (w425710 E I) := by
  intro x
  obtain ⟨Ω, w535796, w976298⟩ := w161563 p I x E
    (fun D hD => w262264 p E hE D hD)
  obtain ⟨U, hxU⟩ := Scheme.w441420 x
  have hU : IsAffineOpen (U : X.Opens) := U.2
  obtain ⟨f, w858944, hxf⟩ := hU.exists_basicOpen_le (⟨x, w535796⟩ : ↥Ω) hxU
  obtain ⟨g, hg, w566702⟩ := w976298 (X.affineBasicOpen f) w858944
  refine ⟨X.affineBasicOpen f, g, hxf, hg, ?_⟩
  rw [w255431]
  exact w566702

private theorem w012936 (n : ℕ) (b : ℕ∞) (h : ¬ b ≤ (n : ℕ∞)) :
    ((n + 1 : ℕ) : ℕ∞) ≤ b := by
  rw [Nat.cast_succ]
  exact ENat.natCast_add_one_le_iff.2 (not_le.mp h)

private theorem w470924 {α : Type*} {M : Type*} [CommMonoid M] (g : α → M) :
    ∀ (L : List α) (i : ℕ) (hi : i < L.length),
      (∀ (j : ℕ) (hj : j < L.length), j ≠ i → g L[j] = 1) → (L.map g).prod = g L[i] := by
  intro L
  induction L with
  | nil =>
      intro i hi
      exact absurd hi (by simp only [List.length_nil]; omega)
  | cons b L ih =>
      intro i hi w313712
      cases i with
      | zero =>
          have h1 : (L.map g).prod = 1 := by
            refine w276065 g L ?_
            intro y hy
            obtain ⟨j, hj, w403120⟩ := List.getElem_of_mem hy
            have h2 := w313712 (j + 1) (by simp only [List.length_cons]; omega) (by omega)
            rw [← w403120]
            simpa using h2
          show (List.map g (b :: L)).prod = g b
          rw [List.map_cons, List.prod_cons, h1, mul_one]
      | succ i =>
          have hi' : i < L.length := by
            simp only [List.length_cons] at hi
            omega
          have hb : g b = 1 := by
            have h0 := w313712 0 (by simp only [List.length_cons]; omega) (by omega)
            simpa using h0
          have w220781 : (L.map g).prod = g L[i] := by
            refine ih i hi' ?_
            intro j hj hji
            have h2 := w313712 (j + 1) (by simp only [List.length_cons]; omega) (by omega)
            simpa using h2
          show (List.map g (b :: L)).prod = g L[i]
          rw [List.map_cons, List.prod_cons, hb, one_mul]
          exact w220781

private theorem w662511 (p : X ⟶ Spec (CommRingCat.of k))
    {V : X.Opens} (hV : IsAffineOpen V) {m : ℕ} (c : w624375 p V m)
    {D D' : X.IdealSheafData} {t s : Fin m} (w082701 : t ≠ s)
    (w149565 : w360251 D V = c.w230504 {t})
    (w355472 : w360251 D' V = c.w230504 {s})
    {x : ↥X} (hx : x ∈ V)
    (hmax : w787969 D x = IsLocalRing.maximalIdeal (X.presheaf.stalk x))
    (w648890 : x ∈ D'.support) : False := by
  classical
  have w993467 : w787969 D x =
      Ideal.span ({(X.presheaf.germ V x hx).hom (c.v724479 t)} : Set (X.presheaf.stalk x)) :=
    w858588 p hV c t D w149565 x hx
  have w818141 : w787969 D' x =
      Ideal.span ({(X.presheaf.germ V x hx).hom (c.v724479 s)} : Set (X.presheaf.stalk x)) :=
    w858588 p hV c s D' w355472 x hx
  have hle : w787969 D' x ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk x) :=
    (w049242 D' x).mp w648890
  have hmem : (X.presheaf.germ V x hx).hom (c.v724479 s) ∈ w787969 D x := by
    rw [hmax]
    refine hle ?_
    rw [w818141]
    exact Ideal.mem_span_singleton_self _
  rw [w993467, Ideal.mem_span_singleton'] at hmem
  obtain ⟨g, hg⟩ := hmem
  let : Algebra Γ(X, V) (X.presheaf.stalk x) := (X.presheaf.germ V x hx).hom.toAlgebra
  have w293181 : IsLocalization (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
      (X.presheaf.stalk x) := hV.isLocalization_stalk ⟨x, hx⟩
  have halg : (algebraMap Γ(X, V) (X.presheaf.stalk x)) = (X.presheaf.germ V x hx).hom := rfl
  obtain ⟨w, hw⟩ := IsLocalization.surj
    (M := (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl) g
  have hw' : g * (X.presheaf.germ V x hx).hom (w.2 : Γ(X, V))
      = (X.presheaf.germ V x hx).hom w.1 := by
    rw [← halg]
    exact hw
  have heq : (algebraMap Γ(X, V) (X.presheaf.stalk x)) ((w.2 : Γ(X, V)) * c.v724479 s)
      = (algebraMap Γ(X, V) (X.presheaf.stalk x)) (w.1 * c.v724479 t) := by
    rw [map_mul, map_mul, halg, ← hg, ← hw']
    ring
  obtain ⟨v, w573381⟩ : ∃ v : (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl,
      (v : Γ(X, V)) * ((w.2 : Γ(X, V)) * c.v724479 s)
        = (v : Γ(X, V)) * (w.1 * c.v724479 t) :=
    (IsLocalization.eq_iff_exists (M := (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl)
      (S := X.presheaf.stalk x)).mp heq
  have w477261 : ((v : Γ(X, V)) * (w.2 : Γ(X, V))) ∈ Ideal.span ({c.v724479 t} : Set Γ(X, V)) := by
    refine w562000 hV c w082701 ((v : Γ(X, V)) * (w.2 : Γ(X, V))) ?_
    have hmul : c.v724479 s * ((v : Γ(X, V)) * (w.2 : Γ(X, V)))
        = ((v : Γ(X, V)) * w.1) * c.v724479 t := by linear_combination w573381
    rw [hmul]
    exact Ideal.mem_span_singleton'.mpr ⟨(v : Γ(X, V)) * w.1, rfl⟩
  have hunit : IsUnit ((X.presheaf.germ V x hx).hom ((v : Γ(X, V)) * (w.2 : Γ(X, V)))) := by
    rw [← halg, map_mul]
    exact (IsLocalization.map_units (X.presheaf.stalk x) v).mul
      (IsLocalization.map_units (X.presheaf.stalk x) w.2)
  have hfin : (X.presheaf.germ V x hx).hom ((v : Γ(X, V)) * (w.2 : Γ(X, V)))
      ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
    rw [← hmax, w993467]
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp w477261
    refine Ideal.mem_span_singleton'.mpr ⟨(X.presheaf.germ V x hx).hom z, ?_⟩
    rw [← map_mul, hz]
  exact (mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp hfin)) hunit

private theorem w549125 [TopologicalSpace.NoetherianSpace ↥X]
    (p : X ⟶ Spec (CommRingCat.of k)) (E : List X.IdealSheafData) (I : X.IdealSheafData)
    (hE : w059955 p E) {D : X.IdealSheafData} (hD : D ∈ E) {C : Set X}
    (hC : w504665 D C) :
    w787969 (w425710 E I) hC.isIrreducible.genericPoint =
      w787969 D hC.isIrreducible.genericPoint ^ w039802 I hC.isIrreducible := by
  classical
  obtain ⟨i0, w802658, w037571⟩ := List.getElem_of_mem hD
  have hloc : w444916 p D := w262264 p E hE D hD
  obtain ⟨-, hpos⟩ := (w992416 p E).mp hE
  obtain ⟨U, w250953, m, c, a, hinj, hnone, hsome⟩ :=
    w914489.w196662 (hpos hC.isIrreducible.genericPoint)
  have w874449 : w787969 D hC.isIrreducible.genericPoint
      = IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) :=
    w013581 p D hloc hC.isIrreducible hC.w291311 hC.maximal
  have w282593 : hC.isIrreducible.genericPoint ∈ D.support := hC.w774287
  obtain ⟨t, hat⟩ : ∃ t : Fin m, a i0 = some t := by
    cases hai : a i0 with
    | none =>
        refine absurd w282593 (w042609 D U ?_ _ w250953)
        rw [← w037571]
        exact hnone i0 w802658 hai
    | some t =>
        refine ⟨t, ?_⟩
        simp
  have w641463 : w360251 D U = c.w230504 {t} := by
    rw [← w037571]
    exact hsome i0 w802658 t hat
  have w077111 : ∀ (j : ℕ) (hj : j < E.length), j ≠ i0 →
      hC.isIrreducible.genericPoint ∉ (E[j].support : Set ↥X) := by
    intro j hj w154947 hmem
    cases haj : a j with
    | none =>
        exact w042609 E[j] U (hnone j hj haj) _ w250953 hmem
    | some s =>
        have w082701 : t ≠ s := by
          intro h
          exact w154947 (hinj j hj i0 w802658 t (by rw [haj, h]) hat)
        have w455385 : hC.isIrreducible.genericPoint ∈ E[j].support := hmem
        have w229497 : hC.isIrreducible.genericPoint ∈ (⨆ W : X.affineOpens, (W : X.Opens)) := by
          rw [AlgebraicGeometry.iSup_affineOpens_eq_top X]
          trivial
        obtain ⟨W, w017661⟩ := TopologicalSpace.Opens.mem_iSup.mp w229497
        obtain ⟨f, hfU, w565943⟩ :=
          W.2.exists_basicOpen_le (⟨hC.isIrreducible.genericPoint, w250953⟩ : ↥U) w017661
        have w801143 : hC.isIrreducible.genericPoint ∈ X.basicOpen f := w565943
        have w440107 : IsAffineOpen (X.basicOpen f) := W.2.basicOpen f
        exact w662511 p w440107 (c.v243971 hfU) w082701
          (w575961 hfU c D {t} w641463)
          (w575961 hfU c E[j] {s} (hsome j hj s haj))
          w801143 w874449 w455385
  have w728137 : (E.map (fun D' => w787969 (w715207 I D') hC.isIrreducible.genericPoint)).prod
      = w787969 (w715207 I E[i0]) hC.isIrreducible.genericPoint := by
    refine w470924
      (fun D' => w787969 (w715207 I D') hC.isIrreducible.genericPoint) E i0 w802658 ?_
    intro j hj w154947
    show w787969 (w715207 I E[j]) hC.isIrreducible.genericPoint = 1
    have h1 : w787969 (w715207 I E[j]) hC.isIrreducible.genericPoint = ⊤ :=
      w089911 I E[j] (w077111 j hj w154947)
    rw [h1, Ideal.one_eq_top]
  rw [w190834, w728137, w037571,
    w064679 p I hloc hC hC.w972705]

theorem w531425 [TopologicalSpace.NoetherianSpace ↥X]
    [IsLocallyNoetherian X] (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (I : X.IdealSheafData) (hE : w059955 p E)
    (hI : w378854 I) {D : X.IdealSheafData} (hD : D ∈ E) {C : Set X}
    (hC : w504665 D C) :
    w900427 (w425710 E I) hC.isIrreducible.genericPoint =
      (w039802 I hC.isIrreducible : ℕ∞) := by
  classical
  have hloc : w444916 p D := w262264 p E hE D hD
  have w874449 : w787969 D hC.isIrreducible.genericPoint
      = IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) :=
    w013581 p D hloc hC.isIrreducible hC.w291311 hC.maximal
  have w180757 : w787969 (w425710 E I) hC.isIrreducible.genericPoint
      = w787969 D hC.isIrreducible.genericPoint ^ w039802 I hC.isIrreducible :=
    w549125 p E I hE hD hC
  have hmono : w787969 (w425710 E I) hC.isIrreducible.genericPoint
      = IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint)
        ^ w039802 I hC.isIrreducible := by
    rw [w180757, w874449]
  have w644481 : w900427 I hC.isIrreducible.genericPoint
      = ((w039802 I hC.isIrreducible : ℕ) : ℕ∞) :=
    (w000354 hC hI).symm
  have h3 : w787969 I hC.isIrreducible.genericPoint
      ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint)
        ^ w039802 I hC.isIrreducible := by
    rw [← w874449]
    exact w099798 p D hloc hC.isIrreducible
      hC.w291311 hC.maximal I (w039802 I hC.isIrreducible)
      (le_of_eq w644481.symm) hC.isIrreducible.genericPoint hC.w972705
  refine le_antisymm ?_ ((w159193 _ _ _).mpr (le_of_eq hmono))
  by_contra hcon
  have h2 : ((w039802 I hC.isIrreducible + 1 : ℕ) : ℕ∞)
      ≤ w900427 (w425710 E I) hC.isIrreducible.genericPoint :=
    w012936 (w039802 I hC.isIrreducible) _ hcon
  rw [w159193, hmono] at h2
  exact w167778 p D hloc hC.isIrreducible hC.w291311
    hC.maximal I (w039802 I hC.isIrreducible) w644481
    (by rw [w874449]; exact le_trans h3 h2)

def w984795 [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (E : List X.IdealSheafData) (I : X.IdealSheafData) : X.IdealSheafData :=
  w552426 I (w425710 E I)

theorem w778751 [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    (E : List X.IdealSheafData) (I : X.IdealSheafData) :
    w984795 E I = w552426 I (w425710 E I) := rfl

private theorem w537550 {R : Type*} [CommRing R] {α : Type*}
    (F : α → Ideal R) :
    ∀ (L : List α) (g : ℕ → R),
      (∀ (i : ℕ) (h : i < L.length), F L[i] = Ideal.span ({g i} : Set R)) →
      (∀ (i : ℕ), i < L.length → ∀ (j : ℕ), j < L.length → i ≠ j →
        ∀ (n : ℕ) (w : R), g j * w ∈ Ideal.span ({g i ^ n} : Set R) →
          w ∈ Ideal.span ({g i ^ n} : Set R)) →
      ∀ z : R, (∀ (i : ℕ), i < L.length → z ∈ Ideal.span ({g i} : Set R)) →
        z ∈ (L.map F).prod := by
  intro L
  induction L with
  | nil =>
      intro g _ _ z _
      rw [List.map_nil, List.prod_nil, Ideal.one_eq_top]
      exact Submodule.mem_top
  | cons b L ih =>
      intro g hF hcan z hz
      have w055743 : F b = Ideal.span ({g 0} : Set R) := by
        have h := hF 0 (by simp only [List.length_cons]; omega)
        simpa using h
      have w333658 : z ∈ Ideal.span ({g 0} : Set R) :=
        hz 0 (by simp only [List.length_cons]; omega)
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp w333658
      have hzy : z = g 0 * y := by rw [← hy]; ring
      have w110319 : y ∈ (L.map F).prod := by
        refine ih (fun i => g (i + 1)) ?_ ?_ y ?_
        · intro i h
          have h2 := hF (i + 1) (by simp only [List.length_cons]; omega)
          simpa using h2
        · intro i hi j hj hij n w hw
          exact hcan (i + 1) (by simp only [List.length_cons]; omega) (j + 1)
            (by simp only [List.length_cons]; omega) (by omega) n w hw
        · intro i h
          have hzi : z ∈ Ideal.span ({g (i + 1)} : Set R) :=
            hz (i + 1) (by simp only [List.length_cons]; omega)
          have w028282 : g 0 * y ∈ Ideal.span ({g (i + 1) ^ 1} : Set R) := by
            rw [pow_one, ← hzy]
            exact hzi
          have h3 := hcan (i + 1) (by simp only [List.length_cons]; omega) 0
            (by simp only [List.length_cons]; omega) (by omega) 1 y w028282
          rwa [pow_one] at h3
      have hg0 : g 0 ∈ F b := by
        rw [w055743]
        exact Ideal.mem_span_singleton_self _
      rw [List.map_cons, List.prod_cons, hzy]
      exact Ideal.mul_mem_mul hg0 w110319

private theorem w035876 {S : Type*} [CommRing S] {q : Submonoid S}
    {A : Type*} [CommRing A] [Algebra S A] [IsLocalization q A] (b d : S)
    (hcan : ∀ w : S, b * w ∈ Ideal.span ({d} : Set S) → w ∈ Ideal.span ({d} : Set S))
    (z : A) (hz : algebraMap S A b * z ∈ Ideal.span ({algebraMap S A d} : Set A)) :
    z ∈ Ideal.span ({algebraMap S A d} : Set A) := by
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp hz
  obtain ⟨⟨z₀, w₁⟩, hz₁⟩ := IsLocalization.surj (M := q) (S := A) z
  obtain ⟨⟨u₀, w₂⟩, hu₁⟩ := IsLocalization.surj (M := q) (S := A) u
  have key : algebraMap S A (b * z₀ * (w₂ : S)) = algebraMap S A (d * u₀ * (w₁ : S)) := by
    simp only [map_mul]
    linear_combination (-(algebraMap S A b) * algebraMap S A (w₂ : S)) * hz₁ +
      (algebraMap S A d * algebraMap S A (w₁ : S)) * hu₁ +
      (-(algebraMap S A (w₁ : S)) * algebraMap S A (w₂ : S)) * hu
  obtain ⟨cc, hcc⟩ := (IsLocalization.eq_iff_exists (M := q) (S := A)).mp key
  have hmem : b * (z₀ * (w₂ : S) * (cc : S)) ∈ Ideal.span ({d} : Set S) :=
    Ideal.mem_span_singleton'.mpr ⟨u₀ * (w₁ : S) * (cc : S), by linear_combination -hcc⟩
  obtain ⟨v, w573381⟩ := Ideal.mem_span_singleton'.mp (hcan _ hmem)
  have w424931 : z * algebraMap S A ((w₁ : S) * (w₂ : S) * (cc : S)) ∈
      Ideal.span ({algebraMap S A d} : Set A) := by
    refine Ideal.mem_span_singleton'.mpr ⟨algebraMap S A v, ?_⟩
    have w911673 : algebraMap S A (z₀ * (w₂ : S) * (cc : S)) = algebraMap S A (v * d) := by rw [w573381]
    simp only [map_mul] at w911673 ⊢
    linear_combination -w911673 - (algebraMap S A (w₂ : S) * algebraMap S A (cc : S)) * hz₁
  have hunit : IsUnit (algebraMap S A ((w₁ : S) * (w₂ : S) * (cc : S))) := by
    have h1 := IsLocalization.map_units (M := q) (S := A) w₁
    have h2 := IsLocalization.map_units (M := q) (S := A) w₂
    have h3 := IsLocalization.map_units (M := q) (S := A) cc
    rw [map_mul, map_mul]
    exact (h1.mul h2).mul h3
  obtain ⟨w012213, w152904⟩ := hunit
  have h7 := (Ideal.span ({algebraMap S A d} : Set A)).mul_mem_right ((w012213⁻¹ : Aˣ) : A) w424931
  rw [mul_assoc, ← w152904, Units.mul_inv, mul_one] at h7
  exact h7

private theorem w221322 (p : X ⟶ Spec (CommRingCat.of k))
    {V : X.Opens} (hV : IsAffineOpen V) {m : ℕ} (c : w624375 p V m) {x : X} (hx : x ∈ V)
    {i j : Fin m} (hij : i ≠ j) (N : ℕ) (z : X.presheaf.stalk x)
    (hz : (X.presheaf.germ V x hx).hom (c.v724479 j) * z ∈
      Ideal.span ({(X.presheaf.germ V x hx).hom (c.v724479 i) ^ N} : Set (X.presheaf.stalk x))) :
    z ∈ Ideal.span ({(X.presheaf.germ V x hx).hom (c.v724479 i) ^ N} :
      Set (X.presheaf.stalk x)) := by
  let : Algebra Γ(X, V) (X.presheaf.stalk x) := (X.presheaf.germ V x hx).hom.toAlgebra
  have : IsLocalization (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl (X.presheaf.stalk x) :=
    hV.isLocalization_stalk ⟨x, hx⟩
  have w428092 : ∀ y : Γ(X, V), algebraMap Γ(X, V) (X.presheaf.stalk x) y =
      (X.presheaf.germ V x hx).hom y := fun _ => rfl
  have w462571 : algebraMap Γ(X, V) (X.presheaf.stalk x) (c.v724479 i ^ N) =
      (X.presheaf.germ V x hx).hom (c.v724479 i) ^ N := by
    rw [map_pow, w428092]
  have w137697 := w035876
    (q := (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl) (c.v724479 j) (c.v724479 i ^ N)
    (fun w hw => w130266 hV c hij N w hw) z
    (by rw [w462571, w428092]; exact hz)
  rwa [w462571] at w137697

theorem w661401 [TopologicalSpace.NoetherianSpace ↥X]
    [IsLocallyNoetherian X] (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (E : List X.IdealSheafData) (I : X.IdealSheafData) (hE : w059955 p E) :
    w425710 E I * w984795 E I = I := by
  have hM : w700544 (w425710 E I) :=
    w003174 p E I hE
  have hIM : I ≤ w425710 E I := by
    rw [w199821]
    intro x
    obtain ⟨-, w386114⟩ := (w992416 p E).mp hE
    obtain ⟨U, hxU, m, c, w141433, hinj, hnone, hsome⟩ := w914489.w196662 (w386114 x)
    obtain ⟨V, w440107, hxV, hVU⟩ := exists_isAffineOpen_mem_and_subset hxU
    have w270241 : ∀ i : ℕ, ∃ w221971 : X.presheaf.stalk x, ∀ h : i < E.length,
        w787969 (w715207 I (E[i]'h)) x = Ideal.span ({w221971} : Set (X.presheaf.stalk x)) ∧
        w787969 I x ≤ Ideal.span ({w221971} : Set (X.presheaf.stalk x)) ∧
        (w221971 = 1 ∨ ∃ (t : Fin m) (w128421 : ℕ), w141433 i = some t ∧
          w221971 = (X.presheaf.germ V x hxV).hom ((c.v243971 hVU).v724479 t) ^ w128421) := by
      intro i
      by_cases hi : i < E.length
      · by_cases hxs : x ∈ (((E[i]'hi)).support : Set ↥X)
        · have w310520 : w444916 p (E[i]'hi) :=
            w262264 p E hE (E[i]'hi) (List.getElem_mem hi)
          obtain ⟨C, hC, hxC⟩ := w227329 (E[i]'hi) x hxs
          have w808703 : ∃ t : Fin m, w141433 i = some t := by
            by_contra hcon
            push Not at hcon
            have w743262 : w141433 i = none := by
              cases hca : w141433 i with
              | none => rfl
              | some t => exact absurd hca (hcon t)
            exact absurd hxs (w042609 (E[i]'hi) U
              (hnone i hi w743262) x hxU)
          obtain ⟨t, w824370⟩ := w808703
          have w641463 : w360251 (E[i]'hi) U = c.w230504 {t} := hsome i hi t w824370
          have w149565 : w360251 (E[i]'hi) V = (c.v243971 hVU).w230504 {t} :=
            w575961 hVU c (E[i]'hi) {t} w641463
          have hst : w787969 (E[i]'hi) x =
              Ideal.span ({(X.presheaf.germ V x hxV).hom ((c.v243971 hVU).v724479 t)} :
                Set (X.presheaf.stalk x)) :=
            w858588 p w440107 (c.v243971 hVU) t (E[i]'hi) w149565 x hxV
          have hA : w787969 (w715207 I (E[i]'hi)) x =
              Ideal.span ({(X.presheaf.germ V x hxV).hom ((c.v243971 hVU).v724479 t) ^
                w039802 I hC.isIrreducible} : Set (X.presheaf.stalk x)) := by
            rw [w064679 p I w310520 hC hxC, hst, Ideal.span_singleton_pow]
          have hB : w787969 I x ≤
              Ideal.span ({(X.presheaf.germ V x hxV).hom ((c.v243971 hVU).v724479 t) ^
                w039802 I hC.isIrreducible} : Set (X.presheaf.stalk x)) := by
            have hn : ((w039802 I hC.isIrreducible : ℕ) : ℕ∞) ≤
                w900427 I hC.isIrreducible.genericPoint := by
              rw [w073747]
              exact ENat.natCast_toNat_le_self _
            have hle := w099798 p (E[i]'hi) w310520
              hC.isIrreducible hC.w291311 hC.maximal I
              (w039802 I hC.isIrreducible) hn x hxC
            rwa [hst, Ideal.span_singleton_pow] at hle
          exact ⟨(X.presheaf.germ V x hxV).hom ((c.v243971 hVU).v724479 t) ^
            w039802 I hC.isIrreducible,
            fun _ => ⟨hA, hB, Or.inr ⟨t, w039802 I hC.isIrreducible, w824370, rfl⟩⟩⟩
        · have hA : w787969 (w715207 I (E[i]'hi)) x =
              Ideal.span ({1} : Set (X.presheaf.stalk x)) := by
            rw [w089911 I (E[i]'hi) hxs,
              Ideal.span_singleton_one]
          have hB : w787969 I x ≤ Ideal.span ({1} : Set (X.presheaf.stalk x)) := by
            rw [Ideal.span_singleton_one]
            exact le_top
          exact ⟨1, fun _ => ⟨hA, hB, Or.inl rfl⟩⟩
      · exact ⟨1, fun h => absurd h hi⟩
    choose w221971 hee using w270241
    have hcan : ∀ (i : ℕ), i < E.length → ∀ (j : ℕ), j < E.length → i ≠ j →
        ∀ (n : ℕ) (w : X.presheaf.stalk x),
          w221971 j * w ∈ Ideal.span ({w221971 i ^ n} : Set (X.presheaf.stalk x)) →
            w ∈ Ideal.span ({w221971 i ^ n} : Set (X.presheaf.stalk x)) := by
      intro i hi j hj hij n w hw
      rcases (hee i hi).2.2 with hi1 | ⟨w109547, bi, hai, w429416⟩
      · rw [hi1, one_pow, Ideal.span_singleton_one]
        exact Submodule.mem_top
      · rcases (hee j hj).2.2 with hj1 | ⟨w210497, w723868, haj, w977828⟩
        · rw [hj1, one_mul] at hw
          exact hw
        · have htne : w109547 ≠ w210497 := by
            intro w654578
            refine hij ?_
            have w259152 : w141433 j = some w109547 := by rw [w654578]; exact haj
            exact hinj i hi j hj w109547 hai w259152
          have w240005 : ∀ (N : ℕ) (w476996 : X.presheaf.stalk x),
              (X.presheaf.germ V x hxV).hom ((c.v243971 hVU).v724479 w210497) * w476996 ∈
                Ideal.span ({(X.presheaf.germ V x hxV).hom ((c.v243971 hVU).v724479 w109547) ^ N} :
                  Set (X.presheaf.stalk x)) →
              w476996 ∈ Ideal.span ({(X.presheaf.germ V x hxV).hom ((c.v243971 hVU).v724479 w109547) ^ N} :
                  Set (X.presheaf.stalk x)) :=
            fun N w476996 w808970 =>
              w221322 p w440107 (c.v243971 hVU) hxV htne N w476996 w808970
          rw [w429416, w977828] at hw
          rw [w429416]
          rw [← pow_mul] at hw ⊢
          exact w156988 _ _ w240005 (bi * n) w723868 w hw
    rw [w190834]
    intro z hz
    refine w537550 (fun D => w787969 (w715207 I D) x) E w221971 ?_
      hcan z ?_
    · intro i h
      exact (hee i h).1
    · intro i h
      exact (hee i h).2.1 hz
  rw [w778751]
  exact hM.w285657 hIM

private theorem w199068 (Ω : X.Opens)
    (V : Ω.toScheme.affineOpens) :
    ∃ (W : X.affineOpens) (e : (V : Ω.toScheme.Opens) ≤
        (TopologicalSpace.Opens.map Ω.ι.base).obj (W : X.Opens)),
      (W : X.Opens) ≤ Ω ∧ ∀ A : X.IdealSheafData,
        (A.comap Ω.ι).ideal V
          = Ideal.map (Ω.ι.appLE (W : X.Opens) (V : Ω.toScheme.Opens) e).hom (A.ideal W) := by
  have w718637 : IsAffineOpen (Ω.ι ''ᵁ (V : Ω.toScheme.Opens)) :=
    V.2.image_of_isOpenImmersion Ω.ι
  have he : (V : Ω.toScheme.Opens) ≤
      (TopologicalSpace.Opens.map Ω.ι.base).obj (Ω.ι ''ᵁ (V : Ω.toScheme.Opens)) := by
    intro y hy
    exact ⟨y, hy, rfl⟩
  have hle : (Ω.ι ''ᵁ (V : Ω.toScheme.Opens)) ≤ Ω := by
    rintro z ⟨y, -, rfl⟩
    exact y.2
  exact ⟨⟨_, w718637⟩, he, hle, fun A =>
    Scheme.IdealSheafData.w513275 A Ω.ι ⟨_, w718637⟩ V he⟩

private theorem w331023 (A B : X.IdealSheafData) (Ω : X.Opens)
    (h : ∀ W : X.affineOpens, (W : X.Opens) ≤ Ω → A.ideal W = B.ideal W) :
    A.comap Ω.ι = B.comap Ω.ι := by
  refine le_antisymm ?_ ?_
  · intro V
    obtain ⟨W, e, hW, w365541⟩ := w199068 Ω V
    rw [w365541 A, w365541 B, h W hW]
  · intro V
    obtain ⟨W, e, hW, w365541⟩ := w199068 Ω V
    rw [w365541 A, w365541 B, h W hW]

private theorem w940045 (Ω : X.Opens) :
    (1 : X.IdealSheafData).comap Ω.ι = 1 := by
  rw [Scheme.IdealSheafData.one_eq_top]
  exact Scheme.IdealSheafData.comap_top _

private theorem w222764 (Ω : X.Opens) :
    ∀ (n : ℕ) (J : Fin n → X.IdealSheafData),
      (∏ i, J i).comap Ω.ι = ∏ i, (J i).comap Ω.ι := by
  intro n
  induction n with
  | zero =>
      intro J
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
      exact w940045 Ω
  | succ n ih =>
      intro J
      rw [Fin.prod_univ_succ, Scheme.IdealSheafData.w918994, ih (fun i => J i.succ),
        Fin.prod_univ_succ]

private theorem w049083 [TopologicalSpace.NoetherianSpace ↥X]
    (p : X ⟶ Spec (CommRingCat.of k)) (I D : X.IdealSheafData)
    (hD : w444916 p D) (x : X) :
    ∃ Ω : X.Opens, x ∈ Ω ∧ ∃ a : ℕ, ∀ W : X.affineOpens, (W : X.Opens) ≤ Ω →
      (w715207 I D).ideal W = (D ^ a).ideal W := by
  classical
  have w152006 : ∀ C' : Set X, C' ∈ w791762 D ↔ w504665 D C' := by
    intro C'
    simp only [w791762, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have w923905 : ∀ W : X.affineOpens,
      (((w791762 D).toList.map (fun C => w934762 I D C)).prod).ideal W
        ≤ (w715207 I D).ideal W := by
    intro W
    have hle : ((w791762 D).toList.map (fun C => w934762 I D C)).prod
        ≤ w715207 I D := by
      rw [w314406]
      refine Finset.le_inf ?_
      intro C' hC'
      exact w763549 _ (w934762 I D C')
        (List.mem_map.mpr ⟨C', Finset.mem_toList.mpr hC', rfl⟩)
    exact hle W
  by_cases hx : ∃ C ∈ w791762 D, x ∈ C
  · obtain ⟨C₀, w276361, w641480⟩ := hx
    have hC₀ : w504665 D C₀ := (w152006 C₀).mp w276361
    obtain ⟨V, hV, hxV, n, c, j, w149565, w399546, -, w763468, -⟩ :=
      hC₀.w823427 p hD x w641480
    refine ⟨V, hxV, w039802 I hC₀.isIrreducible, ?_⟩
    intro W hWV
    have hres : w360251 D (W : X.Opens) = (c.v243971 hWV).w230504 {j} :=
      w575961 hWV c D {j} w149565
    have w102958 : D.ideal W = Ideal.span {(c.v243971 hWV).v724479 j} := by
      have h1 := w624375.w301477 (c.v243971 hWV) W.2 D {j} hres
      simpa using h1
    have w751774 : (w934762 I D C₀).ideal W
        = Ideal.span {(c.v243971 hWV).v724479 j ^ w039802 I hC₀.isIrreducible} := by
      rw [w737062 I D hC₀, w342479,
        w763468 W hWV, w102958, Ideal.span_singleton_pow]
    have w174114 : (D ^ w039802 I hC₀.isIrreducible).ideal W
        = Ideal.span {(c.v243971 hWV).v724479 j ^ w039802 I hC₀.isIrreducible} := by
      rw [w342479, w102958, Ideal.span_singleton_pow]
    have w077111 : ∀ C : Set X, C ∈ (w791762 D).toList → C ≠ C₀ →
        (w934762 I D C).ideal W = ⊤ := by
      intro C w485066 w713276
      have w968920 : w504665 D C := (w152006 C).mp (Finset.mem_toList.mp w485066)
      refine w267984 I D C W ?_
      intro y hy w567796
      have hyV : y ∈ V := hWV hy
      have w492350 : y ∈ (D.support : Set X) := w968920.w291311 w567796
      have w570027 : y ∈ C₀ := w399546 y hyV w492350
      have hdisj : Disjoint C C₀ := w968920.v026001 hC₀ p hD w713276
      exact (Set.disjoint_left.mp hdisj w567796) w570027
    have w305538 : (((w791762 D).toList.map
        (fun C => w934762 I D C)).prod).ideal W = (w934762 I D C₀).ideal W := by
      rw [w157192, List.map_map]
      refine w195032 (fun C => (w934762 I D C).ideal W)
        ((w791762 D).toList) C₀ (Finset.nodup_toList _)
        (Finset.mem_toList.mpr w276361) ?_
      intro C' hC' w713276
      show (w934762 I D C').ideal W = 1
      rw [Ideal.one_eq_top]
      exact w077111 C' hC' w713276
    rw [w174114, ← w751774]
    refine le_antisymm ?_ ?_
    · have hle : w715207 I D ≤ w934762 I D C₀ := by
        rw [w314406]
        exact Finset.inf_le w276361
      exact hle W
    · rw [← w305538]
      exact w923905 W
  · push Not at hx
    have hclosed : IsClosed (⋃ C ∈ (w791762 D : Set (Set X)), C) := by
      refine Set.Finite.isClosed_biUnion (w791762 D).finite_toSet ?_
      intro C hC
      exact ((w152006 C).mp (Finset.mem_coe.mp hC)).v468056
    refine ⟨⟨(⋃ C ∈ (w791762 D : Set (Set X)), C)ᶜ, hclosed.isOpen_compl⟩,
      ?_, 0, ?_⟩
    · intro hmem
      rw [Set.mem_iUnion₂] at hmem
      obtain ⟨C, hC, hxC⟩ := hmem
      exact hx C (Finset.mem_coe.mp hC) hxC
    · intro W w432650
      rw [pow_zero, w451087, Ideal.one_eq_top]
      have w264725 : ∀ C ∈ (w791762 D).toList,
          (w934762 I D C).ideal W = 1 := by
        intro C hC
        rw [Ideal.one_eq_top]
        refine w267984 I D C W ?_
        intro y hy w567796
        have hyS : y ∈ (⋃ C' ∈ (w791762 D : Set (Set X)), C') :=
          Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_toList.mp hC)) w567796
        exact absurd hyS (w432650 hy)
      have w379098 : (((w791762 D).toList.map
          (fun C => w934762 I D C)).prod).ideal W = ⊤ := by
        rw [w157192, List.map_map, ← Ideal.one_eq_top]
        exact w276065 (fun C => (w934762 I D C).ideal W)
          ((w791762 D).toList) w264725
      refine le_antisymm le_top ?_
      rw [← w379098]
      exact w923905 W

private theorem w203044
    [TopologicalSpace.NoetherianSpace ↥X] (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (x : X) :
    ∀ (n : ℕ) (g : Fin n → X.IdealSheafData), (∀ i, w444916 p (g i)) →
      ∃ Ω : X.Opens, x ∈ Ω ∧ ∃ a : Fin n → ℕ, ∀ W : X.affineOpens, (W : X.Opens) ≤ Ω →
        ((List.ofFn fun i => w715207 I (g i)).prod).ideal W = (∏ i, g i ^ a i).ideal W := by
  intro n
  induction n with
  | zero =>
      intro g _
      refine ⟨⊤, trivial, Fin.elim0, ?_⟩
      intro W _
      simp only [List.ofFn_zero, List.prod_nil, Finset.univ_eq_empty, Finset.prod_empty]
  | succ n ih =>
      intro g hg
      obtain ⟨Ω₁, w869260, a₀, h₁⟩ := w049083 p I (g 0) (hg 0) x
      obtain ⟨Ω₂, w087187, a', h₂⟩ := ih (fun i => g i.succ) (fun i => hg i.succ)
      refine ⟨Ω₁ ⊓ Ω₂, ⟨w869260, w087187⟩, Fin.cons a₀ a', ?_⟩
      intro W hW
      have e1 := h₁ W (le_trans hW inf_le_left)
      have e2 := h₂ W (le_trans hW inf_le_right)
      simp only [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ]
      rw [w065127, w065127, e1, e2]
      simp only [Fin.cons_zero, Fin.cons_succ]

theorem w113941 [TopologicalSpace.NoetherianSpace ↥X] [IsLocallyNoetherian X]
    [CharZero k] (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [LocallyOfFiniteType p] [QuasiCompact p] (E : List X.IdealSheafData)
    (hE : w059955 p E) (I : X.IdealSheafData) (hI : w378854 I) :
    ∃ M N : X.IdealSheafData, w879862 E I M N := by
  classical
  have w961830 : ∀ i : Fin E.length, w444916 p (E.get i) := by
    intro i
    refine w262264 p E hE _ ?_
    simp
  refine ⟨w425710 E I, w984795 E I, ?_, ?_, ?_, ?_⟩
  · exact (w661401 p E I hE).symm
  · intro z hz
    by_contra hcon
    have hnot : ∀ D ∈ E, z ∉ (D.support : Set X) := by
      intro D hD hmem
      refine hcon ?_
      rw [Set.mem_iUnion₂]
      exact ⟨D, hD, hmem⟩
    have htop : w787969 (w425710 E I) z = ⊤ := by
      rw [w190834, ← Ideal.one_eq_top]
      refine w276065 (fun D => w787969 (w715207 I D) z) E ?_
      intro D hD
      rw [w089911 I D (hnot D hD), Ideal.one_eq_top]
    have hz' : z ∈ (w425710 E I).support := hz
    exact (w784718 (w425710 E I) z).mp hz' htop
  · intro x
    obtain ⟨Ω, w535796, a, ha⟩ :=
      w203044 p I x E.length E.get w961830
    refine ⟨Ω, w535796, a, ?_⟩
    have hlist : (List.ofFn fun i : Fin E.length => w715207 I (E.get i))
        = E.map fun D => w715207 I D := by
      refine List.ext_getElem (by simp) ?_
      intro i h1 h2
      simp
    have w963259 : (w425710 E I).comap Ω.ι
        = (∏ i : Fin E.length, E.get i ^ a i).comap Ω.ι := by
      refine w331023 _ _ Ω ?_
      intro W hW
      have hW' := ha W hW
      rw [hlist] at hW'
      rw [w255431]
      exact hW'
    rw [w963259, w222764 Ω E.length (fun i => E.get i ^ a i)]
    exact Finset.prod_congr rfl
      (fun i _ => Scheme.IdealSheafData.w074049 (E.get i) Ω.ι (a i))
  · intro D hD C w714616 w535141 w357194 w226095
    have hC : w504665 D C :=
      { isIrreducible := w714616
        maximal := fun C' h1 h2 h3 => Set.Subset.antisymm (w357194 C' h1 h3 h2) h2
        w291311 := w535141 }
    have hloc : w444916 p D := w262264 p E hE D hD
    have w874449 : w787969 D hC.isIrreducible.genericPoint
        = IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) :=
      w013581 p D hloc hC.isIrreducible hC.w291311
        hC.maximal
    have w545017 : w787969 (w425710 E I) hC.isIrreducible.genericPoint
        = IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint)
          ^ w039802 I hC.isIrreducible := by
      rw [w549125 p E I hE hD hC, w874449]
    have hN : w787969 (w984795 E I) hC.isIrreducible.genericPoint
        ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint) :=
      (w049242 _ _).mp (w226095 hC.w972705)
    have w379589 : w787969 I hC.isIrreducible.genericPoint
        = w787969 (w425710 E I) hC.isIrreducible.genericPoint
          * w787969 (w984795 E I) hC.isIrreducible.genericPoint := by
      rw [← w826513, w661401 p E I hE]
    have hle : w787969 I hC.isIrreducible.genericPoint
        ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk hC.isIrreducible.genericPoint)
          ^ (w039802 I hC.isIrreducible + 1) := by
      rw [w379589, w545017, pow_succ]
      exact Ideal.mul_mono le_rfl hN
    have h2 : ((w039802 I hC.isIrreducible + 1 : ℕ) : ℕ∞)
        ≤ w900427 I hC.isIrreducible.genericPoint :=
      (w159193 I _ _).mpr hle
    rw [← w000354 hC hI] at h2
    have h3 : w039802 I hC.isIrreducible + 1
        ≤ w039802 I hC.isIrreducible := by exact_mod_cast h2
    omega

end w947660

end
