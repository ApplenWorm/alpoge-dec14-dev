import P.M32587

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492
open w439130.w966260.v542217 (w007973 w092630)
open w439130.V.v748001 (w714333 w130144)
open Fintype (card)

namespace w255762

private theorem w740001 {p : ℕ} {R : Type} [CommRing R] (x : WittVector p R) (j i : ℕ) :
    (WittVector.init j x).coeff i = if i < j then x.coeff i else 0 := by
  simp only [WittVector.init, WittVector.select, WittVector.coeff_mk]
  split_ifs <;> rfl

private theorem w417627 {p : ℕ} {R : Type} [CommRing R] (x : WittVector p R) (j i : ℕ) :
    (WittVector.tail j x).coeff i = if j ≤ i then x.coeff i else 0 := by
  simp only [WittVector.tail, WittVector.select, WittVector.coeff_mk]
  split_ifs <;> rfl

private theorem w115855 {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    (Y U : WittVector p R) (j : ℕ) :
    (Y + U).coeff j = (Y + WittVector.init j U).coeff j + U.coeff j := by
  set Z := Y + WittVector.init j U with w512847
  have h1 : Y + U = WittVector.init j Z + (WittVector.tail j Z + WittVector.tail j U) := by
    rw [← add_assoc, WittVector.init_add_tail, w512847, add_assoc, WittVector.init_add_tail]
  have hz : ∀ x : WittVector p R, WittVector.tail j x =
      WittVector.verschiebung^[j] ((WittVector.tail j x).shift j) := fun x =>
    WittVector.eq_iterate_verschiebung fun i hi => by simp [w417627, Nat.not_le.mpr hi]
  have hV : WittVector.tail j Z + WittVector.tail j U = WittVector.verschiebung^[j]
      ((WittVector.tail j Z).shift j + (WittVector.tail j U).shift j) := by
    rw [iterate_map_add, ← hz, ← hz]
  have hsum : ∀ i < j, (WittVector.tail j Z + WittVector.tail j U).coeff i = 0 := fun i hi => by
    rw [hV]; exact WittVector.iterate_verschiebung_coeff_eq_zero _ hi
  have hj : (WittVector.tail j Z + WittVector.tail j U).coeff j = Z.coeff j + U.coeff j := by
    have := WittVector.iterate_verschiebung_coeff
      ((WittVector.tail j Z).shift j + (WittVector.tail j U).shift j) j 0
    rw [zero_add] at this
    rw [hV, this, WittVector.add_coeff_zero, WittVector.shift_coeff, WittVector.shift_coeff,
      add_zero,
      w417627, w417627]
    simp only [le_refl, ↓reduceIte]
  rw [h1, WittVector.coeff_add_of_disjoint, hj, w740001]
  · simp only [lt_irrefl, ↓reduceIte, zero_add]
  intro n
  by_cases hn : n < j
  · exact Or.inr (hsum n hn)
  · left; rw [w740001]; simp only [hn, ↓reduceIte]

section w171535
variable {V K : Type} [Field K]

private theorem w944029 {s : Set V} {P : MvPolynomial V K}
    (hP : P ∈ supported K s) {b : V →₀ ℕ} {v : V} (w573381 : v ∉ s) (hb : b v ≠ 0) : P.coeff b = 0 := by
  by_contra h
  rw [mem_supported] at hP
  exact w573381 (hP ((mem_vars_iff_mem_support v).mpr
    ⟨b, mem_support_iff.mpr h, Finsupp.mem_support_iff.mpr hb⟩))

private theorem w136100 {s : Set V} {v : V} (w573381 : v ∉ s) {h P : MvPolynomial V K}
    (hh : h ∈ supported K s) (hP : P ∈ supported K s) {i k : ℕ} (hik : i ≤ k) {b' : V →₀ ℕ}
    (hb' : b' v = 0) :
    ((X v + h) ^ i * P).coeff (b' + Finsupp.single v k) = if i = k then P.coeff b' else 0 := by
  rw [add_pow, Finset.sum_mul, coeff_sum]
  have w220495 : ∀ r ∈ Finset.range (i + 1),
      (X v ^ r * h ^ (i - r) * (i.choose r : MvPolynomial V K) * P).coeff
        (b' + Finsupp.single v k) = if r = k then P.coeff b' else 0 := by
    intro r hr
    have hri : r ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hQ : h ^ (i - r) * (i.choose r : MvPolynomial V K) * P ∈ supported K s :=
      Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hh _)
        (Subalgebra.natCast_mem _ _)) hP
    rw [show X v ^ r * h ^ (i - r) * (i.choose r : MvPolynomial V K) * P =
      X v ^ r * (h ^ (i - r) * (i.choose r : MvPolynomial V K) * P) by ring, X_pow_eq_monomial,
      coeff_monomial_mul']
    have hle : Finsupp.single v r ≤ b' + Finsupp.single v k := by
      intro u
      by_cases hu : u = v
      · subst hu; simp [hb', hri.trans hik]
      · classical
        simp [Ne.symm hu]
    simp only [hle, ↓reduceIte, one_mul]
    by_cases hrk : r = k
    · subst hrk
      have hi : i = r := le_antisymm hik hri
      subst hi
      simp
    · simp only [hrk, ↓reduceIte]
      apply w944029 hQ w573381
      simp only [Finsupp.coe_tsub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply, hb',
        Finsupp.single_eq_same, zero_add]
      omega
  rw [Finset.sum_congr rfl w220495, Finset.sum_ite_eq' (Finset.range (i + 1)) k]
  by_cases hik' : i = k
  · subst hik'; simp
  · have hk : k ∉ Finset.range (i + 1) := fun hk =>
      hik' (le_antisymm hik (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    simp only [hik', hk, ↓reduceIte]

end w171535

section w580153
variable {V K : Type} [Field K]

private def lead (f : MvPolynomial V K) (v : V) (k : ℕ) : MvPolynomial V K :=
  ∑ b ∈ f.support.filter (fun b => b v = k), monomial (b.erase v) (f.coeff b)

private theorem w605343 {s : Set V} {v : V} (w573381 : v ∉ s)
    (σ : MvPolynomial V K →ₐ[K] MvPolynomial V K)
    (w346909 : σ (X v) - X v ∈ supported K s) {f : MvPolynomial V K}
    (hf : ∀ b ∈ f.support, ∀ c : K, σ (monomial (b.erase v) c) ∈ supported K s)
    {k : ℕ} (hk : ∀ b ∈ f.support, b v ≤ k) {b' : V →₀ ℕ} (hb' : b' v = 0) :
    (σ f).coeff (b' + Finsupp.single v k) = (σ (lead f v k)).coeff b' := by
  classical
  have hmono : ∀ (b : V →₀ ℕ) (c : K), σ (monomial b c) =
      (X v + (σ (X v) - X v)) ^ b v * σ (monomial (b.erase v) c) := by
    intro b c
    rw [add_sub_cancel, ← map_pow, ← map_mul, X_pow_eq_monomial, monomial_mul_monomial, one_mul,
      Finsupp.single_add_erase]
  conv_lhs => rw [f.as_sum, map_sum]
  rw [coeff_sum, lead, map_sum, coeff_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [hmono, w136100 w573381 w346909 (hf b hb _) (hk b hb) hb']

private theorem w159400 (key : V → ℕ) (σ : MvPolynomial V K →ₐ[K] MvPolynomial V K)
    (hσ : ∀ u, σ (X u) - X u ∈ supported K {w | key w < key u}) (t : ℕ) {P : MvPolynomial V K}
    (hP : P ∈ supported K {w | key w < t}) : σ P ∈ supported K {w | key w < t} := by
  rw [supported_eq_adjoin_X] at hP
  have : (Algebra.adjoin K (X '' {w | key w < t})).map σ ≤ supported K {w | key w < t} := by
    rw [AlgHom.map_adjoin, Algebra.adjoin_le_iff]
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    have h1 : σ (X u) = X u + (σ (X u) - X u) := by ring
    rw [h1]
    refine Subalgebra.add_mem _ (X_mem_supported.mpr hu) ?_
    exact supported_mono (fun w (hw : key w < key u) => lt_trans hw hu) (hσ u)
  exact this ⟨P, hP, rfl⟩

end w580153

section Induction
variable {V K : Type} [Field K]

private theorem w910399 (ω : V → ℕ) (b : V →₀ ℕ) (v : V) (k : ℕ) :
    Finsupp.weight ω (b + Finsupp.single v k) = Finsupp.weight ω b + k * ω v := by
  rw [map_add]
  simp [Finsupp.weight_apply, Finsupp.sum_single_index]

private theorem w864044 (key : V → ℕ) (hinj : Function.Injective key) (N : ℕ) (ω ω' : V → ℕ)
    (hω : ∀ v, N ≤ key v → ω' v = ω v) (G : Set (MvPolynomial V K →ₐ[K] MvPolynomial V K))
    (hG : ∀ σ ∈ G, ∀ u, σ (X u) - X u ∈ supported K {w | key w < key u}) (c₀ D : ℕ)
    (base : ∀ (f : MvPolynomial V K) (τ : ℕ), f ∈ supported K {w | key w < N} → c₀ < 2 * τ →
      (∀ b ∈ f.support, Finsupp.weight ω b ≤ D) →
      (∀ σ ∈ G, ∀ b ∈ (σ f).support, τ ≤ Finsupp.weight ω b) → f = 0) :
    ∀ (n : ℕ) (f : MvPolynomial V K) (τ : ℕ), f ∈ supported K {w | key w < N + n} →
      (∀ b ∈ f.support, c₀ + 2 * Finsupp.weight ω' b < 2 * τ ∧ Finsupp.weight ω b ≤ D) →
      (∀ σ ∈ G, ∀ b ∈ (σ f).support, τ ≤ Finsupp.weight ω b) → f = 0 := by
  classical
  intro n
  induction n with
  | zero =>
    intro f τ hf hb hσ
    by_cases w029106 : f = 0
    · exact w029106
    obtain ⟨b, w055743⟩ := ne_zero_iff.mp w029106
    have w021028 : b ∈ f.support := mem_support_iff.mpr w055743
    exact base f τ (by simpa using hf) (by have := (hb b w021028).1; omega) (fun b h => (hb b h).2) hσ
  | succ n ih =>
    intro f τ hf hb hσ
    by_cases hex : ∃ v, key v = N + n
    swap
    · simp only [not_exists] at hex
      refine ih f τ (supported_mono (fun w (hw : key w < N + (n + 1)) => ?_) hf) hb hσ
      change key w < N + n
      have := hex w
      omega
    obtain ⟨v, w573381⟩ := hex
    by_contra w029106
    set s : Set V := {w | key w < N + n} with hs
    have hvs : v ∉ s := by simp [hs, w573381]
    set k := f.support.sup (fun b => b v) with w082246
    have hk : ∀ b ∈ f.support, b v ≤ k := fun b hb => Finset.le_sup (f := fun b => b v) hb
    have w405861 : ∀ σ ∈ G, σ (X v) - X v ∈ supported K s := fun σ w174783 => by
      have := hG σ w174783 v
      rwa [w573381] at this
    have w295639 : ∀ b ∈ f.support, ∀ c : K, monomial (b.erase v) c ∈ supported K s := by
      intro b hb c
      rw [mem_supported] at hf ⊢
      intro u hu
      obtain ⟨d, hd, hud⟩ := (mem_vars_iff_mem_support u).mp hu
      have hdb : d = b.erase v := Finset.mem_singleton.mp (support_monomial_subset hd)
      rw [hdb, Finsupp.support_erase, Finset.mem_erase] at hud
      have hu1 : key u < N + (n + 1) := hf ((mem_vars_iff_mem_support u).mpr ⟨b, hb, hud.2⟩)
      have hu2 : key u ≠ N + n := fun h => hud.1 (hinj (h.trans w573381.symm))
      change key u < N + n
      omega
    have w453543 : ∀ σ ∈ G, ∀ P ∈ supported K s, σ P ∈ supported K s := fun σ w174783 P hP =>
      w159400 key σ (hG σ w174783) (N + n) hP
    have w919086 : lead f v k ∈ supported K s :=
      Subalgebra.sum_mem _ fun b hb => w295639 b (Finset.mem_filter.mp hb).1 _
    have w759487 : ∀ b' : V →₀ ℕ, b' v = 0 →
        f.coeff (b' + Finsupp.single v k) = (lead f v k).coeff b' := by
      intro b' hb'
      have := w605343 (σ := AlgHom.id K _) hvs (by simp) (fun b hb c => w295639 b hb c) hk hb'
      simpa using this
    have w579418 : ∀ P ∈ supported K s, ∀ b' ∈ P.support, b' v = 0 := by
      intro P hP b' hb'
      by_contra h
      exact (mem_support_iff.mp hb') (w944029 hP hvs h)
    have w713276 : lead f v k ≠ 0 := by
      have hsupp : f.support.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty]; exact w029106
      obtain ⟨w277002, w055743, w274181⟩ := Finset.exists_mem_eq_sup _ hsupp (fun b => b v)
      intro h0
      have h1 := w759487 (w277002.erase v) (Finsupp.erase_same)
      rw [h0, w082246, w274181, Finsupp.erase_add_single] at h1
      exact (mem_support_iff.mp w055743) (by simpa using h1)
    have w399353 : ω' v = ω v := hω v (by omega)
    refine w713276 (ih (lead f v k) (τ - k * ω v) (by simpa [hs] using w919086) ?_ ?_)
    · intro b' hb'
      have w329127 := w579418 _ w919086 b' hb'
      have hB : b' + Finsupp.single v k ∈ f.support := by
        rw [mem_support_iff, w759487 b' w329127]; exact mem_support_iff.mp hb'
      have h1 := hb _ hB
      rw [w910399, w910399, w399353] at h1
      constructor
      · omega
      · omega
    · intro σ w174783 c hc
      have hσ' := w453543 σ w174783 _ w919086
      have w144612 := w579418 _ hσ' c hc
      have h1 := w605343 hvs σ (w405861 σ w174783) (fun b hb c => w453543 σ w174783 _ (w295639 b hb c)) hk w144612
      have hC : c + Finsupp.single v k ∈ (σ f).support := by
        rw [mem_support_iff, h1]; exact mem_support_iff.mp hc
      have h2 := hσ σ w174783 _ hC
      rw [w910399] at h2
      omega
end Induction

section Witt
variable {p : ℕ} [Fact p.Prime]

private theorem w416160 {R : Type} [CommRing R] (n : ℕ) :
    ((n : WittVector p R)).coeff 0 = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, WittVector.add_coeff_zero, ih, WittVector.one_coeff_zero, Nat.cast_succ]

private theorem w467171 {K R : Type} [Field K] [CommRing R] [Algebra K R] (T : Subalgebra K R)
    {Y Z : WittVector p R} (hY : ∀ i, Y.coeff i ∈ T) (w512847 : ∀ i, Z.coeff i ∈ T) (i : ℕ) :
    (Y + Z).coeff i ∈ T := by
  let Y' : WittVector p T := WittVector.mk p fun i => ⟨Y.coeff i, hY i⟩
  let Z' : WittVector p T := WittVector.mk p fun i => ⟨Z.coeff i, w512847 i⟩
  have w904298 : WittVector.map T.val.toRingHom Y' = Y := by
    ext j; simp [Y', WittVector.map_coeff]
  have w677183 : WittVector.map T.val.toRingHom Z' = Z := by
    ext j; simp [Z', WittVector.map_coeff]
  rw [← w904298, ← w677183, ← map_add, WittVector.map_coeff]
  exact (Y' + Z').coeff i |>.2

variable {K ι : Type} [Field K] {m : ℕ}

private def w027661 (l : ι) : v973332 fun _ : ι => m + 1 := ⟨(l, 0), Nat.succ_pos m⟩

private def v414582 (a : ι → ℕ) : (v129527 K fun _ : ι => m + 1) →ₐ[K] v129527 K fun _ : ι => m + 1 :=
  ev K _ (fun l => (a l : WittVector p (v129527 K fun _ : ι => m + 1)) + w317477 p _ K l)

omit [Fact p.Prime] in
private theorem w995281 (l : ι) (i : ℕ) :
    (w317477 p (fun _ : ι => m + 1) K l).coeff i =
      if h : i < m + 1 then X (⟨(l, i), h⟩ : v973332 fun _ : ι => m + 1) else 0 := by
  simp only [w317477, WittVector.coeff_mk]
  split_ifs <;> rfl

private theorem w900849 (a : ι → ℕ) (u : v973332 fun _ : ι => m + 1) :
    v414582 (p := p) (K := K) a (X u) =
      ((a u.1.1 : WittVector p (v129527 K fun _ : ι => m + 1)) + w317477 p _ K u.1.1).coeff u.1.2 := by
  simp only [v414582, ev]
  exact aeval_X _ _

private theorem w883038 (a : ι → ℕ) (u : v973332 fun _ : ι => m + 1) :
    v414582 (p := p) (K := K) a (X u) - X u ∈
      supported K {w : v973332 fun _ : ι => m + 1 | w.1.2 < u.1.2} := by
  rcases u with ⟨⟨l, j⟩, hj⟩
  have hX := w900849 (p := p) (K := K) a ⟨(l, j), hj⟩
  rw [hX]
  change ((a l : WittVector p (v129527 K fun _ : ι => m + 1)) + w317477 p _ K l).coeff j - X ⟨(l, j), hj⟩ ∈
    supported K {w : v973332 fun _ : ι => m + 1 | w.1.2 < j}
  rw [w115855]
  convert w467171 (supported K {w : v973332 fun _ : ι => m + 1 | w.1.2 < j})
    (Y := (a l : WittVector p (v129527 K fun _ : ι => m + 1)))
    (Z := WittVector.init j (w317477 p _ K l)) ?_ ?_ j
    using 1
  · rw [w995281, dite_eq_left_of_eq_true (eq_true hj)]
    exact add_sub_cancel_right _ _
  · intro i
    rw [← map_natCast (WittVector.map (algebraMap K (v129527 K fun _ : ι => m + 1))),
      WittVector.map_coeff]
    exact Subalgebra.algebraMap_mem _ _
  · intro i
    rw [w740001, w995281]
    by_cases h1 : i < j
    · by_cases h2 : i < m + 1
      · simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
        exact (X_mem_supported (R := K) (s := {w : v973332 fun _ : ι => m + 1 | w.1.2 < j})
          (i := ⟨(l, i), h2⟩)).mpr h1
      · simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
        exact Subalgebra.zero_mem _
    · simp only [h1, ↓reduceIte]
      exact Subalgebra.zero_mem _

private theorem w953612 (a : ι → ℕ) (l : ι) :
    v414582 (p := p) (K := K) (m := m) a (X (w027661 l)) = C (a l : K) + X (w027661 l) := by
  rw [w900849]
  change ((a l : WittVector p (v129527 K fun _ : ι => m + 1)) + w317477 p _ K l).coeff 0 = _
  rw [WittVector.add_coeff_zero, w416160, w995281,
    dite_eq_left_of_eq_true (eq_true (Nat.succ_pos m)),
    map_natCast]
  rfl

end Witt

section Base
variable {p : ℕ} [Fact p.Prime] {K ι : Type} [Field K] [Fintype ι] {m : ℕ}

private def w769211 (v : v973332 fun _ : ι => m + 1) : ℕ :=
  v.1.2 * card ι + (Fintype.equivFin ι v.1.1 : ℕ)

private theorem w519877 : Function.Injective (w769211 (ι := ι) (m := m)) := by
  rintro ⟨⟨l, j⟩, hj⟩ ⟨⟨l', j'⟩, hj'⟩ h
  simp only [w769211] at h
  have hi := (Fintype.equivFin ι l).2
  have hi' := (Fintype.equivFin ι l').2
  have w610183 : j = j' := by
    rcases lt_trichotomy j j' with hlt | heq | hgt
    · have : (j + 1) * card ι ≤ j' * card ι := Nat.mul_le_mul_right _ hlt
      rw [add_mul, one_mul] at this
      linarith
    · exact heq
    · have : (j' + 1) * card ι ≤ j * card ι := Nat.mul_le_mul_right _ hgt
      rw [add_mul, one_mul] at this
      linarith
  subst w610183
  have h1 : Fintype.equivFin ι l = Fintype.equivFin ι l' := Fin.ext (by omega)
  have hl : l = l' := (Fintype.equivFin ι).injective h1
  subst hl
  rfl

private theorem w024455 {v : v973332 fun _ : ι => m + 1}
    (h : w769211 v < card ι) :
    v.1.2 = 0 := by
  by_contra h0
  have : card ι ≤ v.1.2 * card ι := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h0)
  simp only [w769211] at h
  omega

private theorem w111587 (v : v973332 fun _ : ι => m + 1) : w769211 v < card ι + card ι * m := by
  have w573381 : v.1.2 ≤ m := Nat.lt_succ_iff.mp v.2
  have hi := (Fintype.equivFin ι v.1.1).2
  have : v.1.2 * card ι ≤ m * card ι := Nat.mul_le_mul_right _ w573381
  simp only [w769211]
  rw [mul_comm (card ι) m]
  omega

omit [Fintype ι] in
private theorem w065031 : Function.Injective (w027661 (ι := ι) (m := m)) := by
  intro l l' h
  have := congrArg (fun v : v973332 fun _ : ι => m + 1 => v.1.1) h
  simpa [w027661] using this

omit [Fact p.Prime] [Fintype ι] in
private theorem w761563 (b : ι →₀ ℕ) :
    Finsupp.weight (fun v : v973332 fun _ : ι => m + 1 => p ^ v.1.2) (Finsupp.mapDomain w027661 b) =
      b.degree := by
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_mul])]
  simp [w027661, Finsupp.degree_apply, Finsupp.sum]

end Base

section Main
variable {p : ℕ} [Fact p.Prime] {K ι : Type} [Field K] [CharP K p] [Fintype ι] {m : ℕ}

private def w623496 (B : ℕ) : Set ((v129527 K fun _ : ι => m + 1) →ₐ[K] v129527 K fun _ : ι => m + 1) :=
  {σ | ∃ a : ι → ℕ, (∀ l, 1 ≤ a l ∧ a l ≤ B) ∧ σ = v414582 (p := p) a}

private theorem w876749 (w374813 : w668204) {B d : ℕ} (w790301 : B < p) (hB : 2 * card ι * d < B)
    (f : v129527 K fun _ : ι => m + 1) (τ : ℕ) (hf : f ∈ supported K {w | w769211 w < card ι})
    (hτ : p ^ m < 2 * τ)
    (w795580 : ∀ b ∈ f.support,
      Finsupp.weight (fun v : v973332 fun _ : ι => m + 1 => p ^ v.1.2) b ≤ d * p ^ m)
    (w472461 : ∀ σ ∈ w623496 (p := p) B, ∀ b ∈ (σ f).support,
      τ ≤ Finsupp.weight (fun v : v973332 fun _ : ι => m + 1 => p ^ v.1.2) b) : f = 0 := by
  classical
  have hrange : (f.vars : Set (v973332 fun _ : ι => m + 1)) ⊆ Set.range (w027661 (m := m)) := by
    intro w hw
    have hk : w769211 w < card ι := (mem_supported.mp hf) hw
    have h0 := w024455 hk
    refine ⟨w.1.1, ?_⟩
    rcases w with ⟨⟨l, j⟩, hj⟩
    simp only at h0
    subst h0
    rfl
  obtain ⟨g, rfl⟩ := exists_rename_eq_of_vars_subset_range f (w027661 (m := m))
    (w065031 (ι := ι) (m := m)) hrange
  suffices hg : g = 0 by rw [hg, map_zero]
  set A : Finset K := (Finset.Icc 1 B).image (fun i : ℕ => (i : K)) with hA
  have w463607 : A.card = B := by
    rw [hA, Finset.card_image_of_injOn, Nat.card_Icc, Nat.add_sub_cancel]
    intro i hi j hj hij
    have hi' : i < p := lt_of_le_of_lt (Finset.mem_Icc.mp hi).2 w790301
    have hj' : j < p := lt_of_le_of_lt (Finset.mem_Icc.mp hj).2 w790301
    have := (CharP.natCast_eq_natCast K p).mp hij
    exact Nat.ModEq.eq_of_lt_of_lt this hi' hj'
  refine w374813 K ι A (d * p ^ m) τ g ?_ ?_ ?_
  · refine Finset.sup_le fun b hb => ?_
    have hb' : Finsupp.mapDomain (w027661 (m := m)) b ∈ (rename (w027661 (m := m)) g).support := by
      rw [support_rename_of_injective (w065031 (ι := ι) (m := m))]
      exact Finset.mem_image_of_mem _ hb
    have := w795580 _ hb'
    rw [w761563] at this
    simpa [Finsupp.degree_apply, Finsupp.sum] using this
  · rw [w463607]
    have h1 : (2 * card ι * d + 1) * p ^ m ≤ B * p ^ m := Nat.mul_le_mul_right _ hB
    have h2 : B * p ^ m < B * (2 * τ) := Nat.mul_lt_mul_of_pos_left hτ (by omega)
    have e1 : (2 * card ι * d + 1) * p ^ m = 2 * (card ι * (d * p ^ m)) + p ^ m := by ring
    have e2 : B * (2 * τ) = 2 * (B * τ) := by ring
    rw [e1] at h1
    rw [e2] at h2
    generalize card ι * (d * p ^ m) = X at *
    generalize B * p ^ m = Y at *
    generalize B * τ = Z at *
    omega
  · intro a ha b hb
    have w816570 : ∀ l, ∃ i : ℕ, (1 ≤ i ∧ i ≤ B) ∧ (i : K) = a l := fun l => by
      obtain ⟨i, hi, hia⟩ := Finset.mem_image.mp (ha l)
      exact ⟨i, Finset.mem_Icc.mp hi, hia⟩
    choose a' ha' hcast using w816570
    have hcomp : (v414582 (p := p) (K := K) (m := m) a').comp (rename (w027661 (m := m))) =
        (rename (w027661 (m := m))).comp (aeval fun l => C (a l) + X l) := by
      apply MvPolynomial.algHom_ext
      intro l
      simp only [AlgHom.comp_apply, rename_X, aeval_X, map_add, algHom_C, w953612,
        hcast]
      rfl
    have hmem : Finsupp.mapDomain (w027661 (m := m)) b ∈
        (v414582 (p := p) (K := K) (m := m) a' (rename (w027661 (m := m)) g)).support := by
      have := congrArg (fun φ => φ g) hcomp
      simp only [AlgHom.comp_apply] at this
      rw [this, support_rename_of_injective (w065031 (ι := ι) (m := m))]
      exact Finset.mem_image_of_mem _ hb
    have := w472461 _ ⟨a', ha', rfl⟩ _ hmem
    rwa [w761563] at this

end Main

end w255762

open w255762 in
theorem w628840 : w255762 := by
  intro w374813 p _ m B d K ι _ _ _ f w790301 hB hf w472461
  classical
  refine w864044 (w769211 (ι := ι) (m := m)) w519877 (card ι)
    (fun v : v973332 fun _ : ι => m + 1 => p ^ v.1.2)
    (fun v : v973332 fun _ : ι => m + 1 => if v.1.2 = 0 then 0 else p ^ v.1.2) ?_ (w623496 (p := p) B) ?_
    (p ^ m) (d * p ^ m) ?_ (card ι * m) f (p ^ m) ?_ ?_ ?_
  · intro v w573381
    have : v.1.2 ≠ 0 := fun h0 => by
      simp only [w769211, h0, zero_mul, zero_add] at w573381
      exact absurd w573381 (not_le.mpr (Fintype.equivFin ι v.1.1).2)
    simp [this]
  · rintro σ ⟨a, -, rfl⟩ u
    refine supported_mono ?_ (w883038 a u)
    intro w hw
    change w.1.2 < u.1.2 at hw
    change w769211 w < w769211 u
    have hi := (Fintype.equivFin ι w.1.1).2
    have h1 : (w.1.2 + 1) * card ι ≤ u.1.2 * card ι := Nat.mul_le_mul_right _ hw
    rw [add_mul, one_mul] at h1
    unfold w769211
    omega
  · intro g τ hg hτ w795580 hg'
    exact w876749 w374813 w790301 hB g τ hg hτ w795580 hg'
  · rw [mem_supported]
    intro w _
    exact w111587 w
  · intro b hb
    obtain ⟨h1, h2⟩ := hf b hb
    refine ⟨?_, h2⟩
    have hle :
        Finsupp.weight (fun v : v973332 fun _ : ι => m + 1 => if v.1.2 = 0 then 0 else p ^ v.1.2) b ≤
        Finsupp.weight (fun v : v973332 fun _ : ι => m + 1 => v.1.2 * p ^ v.1.2) b := by
      rw [Finsupp.weight_apply, Finsupp.weight_apply]
      refine Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ ?_
      split_ifs with h
      · exact Nat.zero_le _
      · exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h)
    omega
  · rintro σ ⟨a, ha, rfl⟩ c hc
    exact w472461 a ha c hc


end w439130.w078010
