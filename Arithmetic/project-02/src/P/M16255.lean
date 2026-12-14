module
public import P.M51820

@[expose] public section

noncomputable section

open NumberField Module w351061
open w439130.v896959 (w627752)

namespace w439130.w250134

open w357961 w357961.w560388.w846893 MvPolynomial

section w776098

variable {A : Type} [CommRing A] {p : ℕ} [Fact p.Prime] {ζ : Type} {e : ζ → A}

private def w613341 (p : ℕ) [Fact p.Prime] (e : ζ → A) (γ : ℝ) (r : w499213 p A) : Prop :=
  ∃ R ∈ w271546 p (fun _ : ζ => 2) (w080701.w702044 p) 1 γ,
    ∀ y : w281707 p A, r y = ev (w080701.w702044 p) (fun _ : ζ => 2) (fun i => y (e i)) R

private theorem w613341.mono {γ γ' : ℝ} {r : w499213 p A} (h : w613341 p e γ r) (hγ : γ ≤ γ') :
    w613341 p e γ' r := by
  obtain ⟨R, hR, hr⟩ := h
  exact ⟨R, w606670.2 fun a ha => (w606670.1 hR a ha).trans hγ, hr⟩

private theorem w613341.mul {γ γ' : ℝ} {r s : w499213 p A} (hr : w613341 p e γ r) (hs : w613341 p e γ' s) :
    w613341 p e (γ + γ') (r * s) := by
  obtain ⟨R, hR, hr⟩ := hr
  obtain ⟨S, hS, hs⟩ := hs
  exact ⟨R * S, w294710 hR hS, fun y => by rw [Pi.mul_apply, hr, hs, map_mul]⟩

private theorem w121561 : w613341 p e 0 1 :=
  ⟨1, by simpa using w539713 (Submodule.zero_mem (w271546 p (fun _ : ζ => 2) (w080701.w702044 p) 1 0)) 0,
    fun y => by simp⟩

private def w390125 (i : ζ) (j : ℕ) (hj : j < 2) : v973332 fun _ : ζ => 2 := ⟨(i, j), hj⟩

private theorem w981621 (i : ζ) {j : ℕ} (hj : j < 2) :
    w613341 p e ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ 2) fun y : w281707 p A => (y (e i)).coeff j := by
  refine ⟨MvPolynomial.X (w390125 i j hj), w606670.2 fun a ha => ?_, fun y => by simp only [ev, aeval_X]; rfl⟩
  classical
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at ha
  split_ifs at ha with h
  · subst h
    rw [v957260, Finsupp.weight_single, one_smul, Pi.one_apply, one_mul]
    exact le_refl _
  · exact absurd rfl ha

private theorem w042482 {Z : Set A} (w512847 : Z ⊆ Set.range e) {j : ℕ} (hj : j < 2) (s : Multiset A)
    (hs : ∀ z ∈ s, z ∈ Z) :
    w613341 p e (s.card * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ 2))
      (s.map fun z => fun y : w281707 p A => (y z).coeff j).prod := by
  induction s using Multiset.induction_on with
  | empty => simpa using (w121561 : w613341 p e 0 1)
  | cons a s ih =>
    obtain ⟨i, rfl⟩ := w512847 (hs _ (Multiset.mem_cons_self _ s))
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    refine ((w981621 i hj).mul (ih fun z hz => hs z (Multiset.mem_cons_of_mem hz))).mono (le_of_eq ?_)
    push_cast
    ring

private theorem w014560 {Z : Set A} (w512847 : Z ⊆ Set.range e) {n : ℕ} {r : w499213 p A}
    (hr : r ∈ w714333 p Z n) : w613341 p e (n / p) r := by
  induction hr using Submodule.span_induction with
  | mem r hr =>
    obtain ⟨s, t, hs, ht, hn, rfl⟩ := hr
    have h0 : (⇑(v545052 p) : A → w499213 p A) = fun z y => (y z).coeff 0 := by
      funext z y
      simp
    have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have hn' : (s.card : ℝ) + p * t.card ≤ n := by exact_mod_cast hn
    rw [h0]
    refine ((w042482 w512847 (j := 0) (by norm_num) s hs).mul
      (w042482 w512847 (j := 1) (by norm_num) t ht)).mono ?_
    rw [le_div_iff₀ hp]
    calc _ = (s.card : ℝ) + p * t.card := by field_simp; ring
      _ ≤ n := hn'
  | zero => exact ⟨0, Submodule.zero_mem _, fun y => by simp⟩
  | add r s _ _ hr hs =>
    obtain ⟨R, hR, hr⟩ := hr
    obtain ⟨S, hS, hs⟩ := hs
    exact ⟨R + S, Submodule.add_mem _ hR hS, fun y => by rw [Pi.add_apply, hr, hs, map_add]⟩
  | smul c r _ hr =>
    obtain ⟨R, hR, hr⟩ := hr
    exact ⟨c • R, Submodule.smul_mem _ c hR, fun y => by rw [Pi.smul_apply, hr, map_smul]⟩

end w776098

private def w795208 {ι A S : Type} [CommRing A] [CommRing S] {g : ι → A}
    (hg : Function.Surjective (aeval g : MvPolynomial ι ℤ →ₐ[ℤ] A)) (x : ι → S)
    (hx : w604488 (RingHom.ker (aeval g : MvPolynomial ι ℤ →ₐ[ℤ] A)) x) : A →+* S :=
  (aeval g : MvPolynomial ι ℤ →ₐ[ℤ] A).toRingHom.liftOfSurjective hg
    ⟨(aeval x).toRingHom, fun q hq => RingHom.mem_ker.2 (hx q hq)⟩

private theorem w292430 {ι A S : Type} [CommRing A] [CommRing S] {g : ι → A}
    (hg : Function.Surjective (aeval g : MvPolynomial ι ℤ →ₐ[ℤ] A)) (x : ι → S)
    (hx : w604488 (RingHom.ker (aeval g : MvPolynomial ι ℤ →ₐ[ℤ] A)) x) (l : ι) : w795208 hg x hx (g l) = x l := by
  have h := RingHom.liftOfSurjective_comp_apply (aeval g : MvPolynomial ι ℤ →ₐ[ℤ] A).toRingHom hg
    ⟨(aeval x).toRingHom, fun q hq => RingHom.mem_ker.2 (hx q hq)⟩ (X l)
  simpa [w795208] using h

theorem w889706 (w887421 : w162056) {A φ : Type} [CommRing A] [Algebra.FiniteType ℤ A]
    [Finite φ] {Z : φ → Set A} (w512847 : ∀ f, (Z f).Finite) {β : φ → A} (hβ : ∀ f, IsUnit (β f))
    (w694793 : w302953 Z β) {Ω : Type*} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] {d : ℕ}
    (hd : ∀ o, finrank ℚ (F o) = d) {J : Ω → ℝ} (t : ∀ o, A →+* F o)
    (ht' : ∀ a : A, ∃ C : ℝ, ∀ o, ht (t o a) ≤ C * max 1 (J o)) (w513829 : ∀ o, 1 ≤ J o) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ > (0 : ℝ), ∀ (o : Ω) (a : InfinitePlace (F o) → φ) (b : FinitePlace (F o) → φ), w627752 (F o) ≤ ρ * J o →
      (∀ w, ∀ z ∈ Z (b w), w (t o z) ≤ 1) → (∀ v, ∀ z ∈ Z (a v), v (t o z) ≤ Real.exp (ρ * J o)) →
      w136331 (fun f => t o (β f)) a b < δ * J o := by
  classical
  have : Fintype φ := Fintype.ofFinite φ
  obtain ⟨k, hk⟩ := w694793
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra ℤ A).FG)
  let T : Finset A := s ∪ (Set.finite_iUnion w512847).toFinset ∪ Finset.univ.image β ∪ {0}
  have w941848 : ∀ a ∈ s, a ∈ T := fun a ha => by simp [T, ha]
  have hZT : ∀ f, ∀ a ∈ Z f, a ∈ T := fun f a ha => by
    simp only [T, Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_iUnion]
    exact Or.inl (Or.inl (Or.inr ⟨f, ha⟩))
  have w813904 : ∀ f, β f ∈ T := fun f => by simp [T]
  have w712439 : (0 : A) ∈ T := by simp [T]
  have hg : Function.Surjective (aeval Subtype.val : MvPolynomial T ℤ →ₐ[ℤ] A) := by
    rw [← AlgHom.range_eq_top, aeval_range, eq_top_iff, ← hs]
    exact Algebra.adjoin_mono fun a ha => ⟨⟨a, w941848 a ha⟩, rfl⟩
  let I : Ideal (MvPolynomial T ℤ) := RingHom.ker (aeval Subtype.val : MvPolynomial T ℤ →ₐ[ℤ] A)
  have hlift : ∀ {S : Type} [CommRing S] (x : T → S) (hx : w604488 I x) (l : T), w795208 hg x hx l.1 = x l :=
    fun x hx l => w292430 hg x hx l
  let z : φ → T → T := fun f i => if (i : A) ∈ Z f then i else ⟨0, w712439⟩
  let β' : φ → T := fun f => ⟨β f, w813904 f⟩
  have w624771 : w129244 I z β' k := by
    intro p _ hp x₀ hx₀ _
    obtain ⟨Φ, w120671, hΦ⟩ := hk p hp (w795208 hg x₀ hx₀)
    choose r hr w905033 using hΦ
    have hrep : ∀ f, w613341 p (fun i => (z f i : A)) (k : ℝ) (r f) := fun f => by
      have h := w014560 (e := fun i => (z f i : A))
        (fun a ha => ⟨⟨a, hZT f a ha⟩, by simp [z, ha]⟩) (hr f)
      have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
      rwa [Nat.cast_mul, mul_div_assoc, div_self hp0, mul_one] at h
    choose R hR w599816 using hrep
    have key : ∀ x (hx : w604488 I x) f, w011551 p z β' R x f = Φ (w795208 hg x hx) := by
      intro x hx f
      have e1 : x (β' f) = w795208 hg x hx (β f) := (hlift x hx (β' f)).symm
      have e2 : (fun i => x (z f i)) = fun i => w795208 hg x hx (z f i : A) :=
        funext fun i => (hlift x hx _).symm
      show (x (β' f)).coeff 0 ^ p * ev _ _ (fun i => x (z f i)) (R f) = _
      rw [e1, e2, w905033 f]
      simp only [Pi.mul_apply, Pi.pow_apply, w395258, w599816 f]
    refine ⟨R, hR, fun f => ?_, fun x hx _ f f' => by rw [key x hx f, key x hx f']⟩
    rw [key x₀ hx₀ f]
    exact w120671
  choose w201609 hCf using ht'
  obtain ⟨ρ, hρ, w694965⟩ := w887421 T T φ I z β' k w624771 d δ hδ (∑ l : T, max 0 (w201609 l))
  refine ⟨ρ, hρ, fun o a b w970660 hb ha => ?_⟩
  have w632629 : 0 ≤ J o := zero_le_one.trans (w513829 o)
  refine w694965 (F o) (hd o) (J o) (fun l => t o l) a b w970660 ?_ ?_ ?_ ?_ ?_
  · intro q hq
    have h := MvPolynomial.comp_aeval_apply (f := (Subtype.val : T → A)) (t o).toIntAlgHom q
    rw [RingHom.mem_ker.1 hq, map_zero] at h
    exact h.symm
  · intro l
    calc ht (t o l) ≤ w201609 l * max 1 (J o) := hCf l o
      _ = w201609 l * J o := by rw [max_eq_right (w513829 o)]
      _ ≤ max 0 (w201609 l) * J o := mul_le_mul_of_nonneg_right (le_max_right _ _) w632629
      _ ≤ (∑ l : T, max 0 (w201609 l)) * J o := mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := fun l : T => max 0 (w201609 l)) (fun _ _ => le_max_left _ _) (Finset.mem_univ l)) w632629
  · exact fun f => ((hβ f).map (t o)).ne_zero
  · intro w i
    by_cases h : (i : A) ∈ Z (b w)
    · simpa [z, h] using hb w _ h
    · simp [z, h]
  · intro v i
    by_cases h : (i : A) ∈ Z (a v)
    · simpa [z, h] using ha v _ h
    · simpa [z, h] using (Real.exp_pos _).le

end w439130.w250134
