module
public import P.M10469
public import P.M81211

@[expose] public section

noncomputable section
namespace w439130.w966260.Loc
namespace w604970
open w357961.w560388.w846893 MvPolynomial w439130.w966260.Core

theorem w392619 {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) (F : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (w294026 c (X : ι → MvPolynomial ι ℤ) F) = w294026 c x F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [w294026]
  | add F G hF hG => simp only [map_add, hF, hG]
  | mul_X F v hF =>
    rw [map_mul, map_mul, map_mul, hF]
    rcases v with g | l <;> simp [w294026]

theorem w336445 (hG : w802876) (p : ℕ) [Fact p.Prime] {σ ν ζ : Type} (n : ℕ) (hn : 0 < n)
    (D : MvPolynomial (σ ⊕ ν) ℤ) (b : ζ → MvPolynomial (σ ⊕ ν) ℤ) (i : ν)
    (Q₀ : v129527 (w357961.w080701.w702044 p) fun _ : σ => n) (K : ℝ)
    (h : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (w357961.w080701.w702044 p) Ω] [CharP Ω p]
      (x : w300491 p (σ ⊕ ν) Ω), (aeval x D).coeff 0 ≠ 0 →
      ∃ R ∈ w271546 p (fun _ : ζ => n) (w357961.w080701.w702044 p) 1 K, ∃ y : w300491 p ζ Ω,
        (∀ w, aeval x D * y w = aeval x (b w)) ∧
        ev _ _ (fun l => x (.inl l)) Q₀ = (x (.inr i)).coeff 0 ^ p ^ (n - 1) * ev _ _ y R) :
    ∃ R ∈ w271546 p (fun _ : ζ => n) (w357961.w080701.w702044 p) 1 K, w049283 p n D b i Q₀ R := by
  classical
  let A := v129527 (w357961.w080701.w702044 p) fun _ : σ ⊕ ν => n
  let Ω := AlgebraicClosure (FractionRing A)
  let j : A →ₐ[w357961.w080701.w702044 p] Ω :=
    (IsScalarTower.toAlgHom (w357961.w080701.w702044 p) (FractionRing A) Ω).comp
      (IsScalarTower.toAlgHom (w357961.w080701.w702044 p) A (FractionRing A))
  have hj : Function.Injective j := fun a b hab =>
    IsFractionRing.injective A (FractionRing A) ((algebraMap (FractionRing A) Ω).injective hab)
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap (w357961.w080701.w702044 p) Ω).injective p
  by_cases hD : (aeval (w300491.map j.toRingHom (w317477 p _ (w357961.w080701.w702044 p))) D).coeff 0 = 0
  · exact ⟨0, zero_mem _, hG p n D b i Q₀ 0 Ω j 0 hn hj (Or.inl hD)⟩
  · obtain ⟨R, hR, y, hy, hq⟩ := h Ω _ hD
    exact ⟨R, hR, hG p n D b i Q₀ R Ω j y hn hj (Or.inr ⟨hy, hq⟩)⟩


theorem w394340 {p : ℕ} [Fact p.Prime] {K ι κ : Type} [CommRing K] {dep : ι → ℕ} {w103486 : κ → ℕ} {S : Type}
    [CommRing S] [Algebra K S] (φ : κ → ι) (h : ∀ k, w103486 k = dep (φ k)) (z : w300491 p ι S) (Q : v129527 K w103486) :
    ev K dep z (rename (w270500.w405203 φ h) Q) = ev K w103486 (fun k => z (φ k)) Q := by
  rw [ev, ev, aeval_rename]
  rfl

abbrev v696134 (σ φ : Type) (M : Option φ → ℕ) : Type := (Σ f : Option φ, Fin (M f)) ⊕ (σ ⊕ Unit)

section Data
variable {γ σ ν ζ φ : Type} [Fintype φ] {δ : ℕ} (D' : Option φ → MvPolynomial (γ ⊕ (σ ⊕ w373012 ν ζ φ δ)) ℤ)
  (N M : Option φ → ℕ) (b' : ∀ f, Fin (M f) → MvPolynomial (γ ⊕ (σ ⊕ w373012 ν ζ φ δ)) ℤ)

def w146250 : γ ⊕ (σ ⊕ w373012 ν ζ φ δ) := .inr (.inr (.inr (.inl ())))

def w060813 : MvPolynomial (γ ⊕ (σ ⊕ w373012 ν ζ φ δ)) ℤ := ∏ f, D' f ^ (N f + 1)

def v198511 : MvPolynomial (γ ⊕ (σ ⊕ w373012 ν ζ φ δ)) ℤ := X w146250 * w060813 D' N

open Classical in
def w136368 (f : Option φ) : v696134 σ φ M → MvPolynomial (γ ⊕ (σ ⊕ w373012 ν ζ φ δ)) ℤ :=
  Sum.elim (fun s => if s.1 = f then X w146250 * b' s.1 s.2 * D' s.1 * ∏ f' ∈ Finset.univ.erase s.1, D' f' ^ (N f' + 1) else 0)
    fun _ => 0

def w542889 : v696134 σ φ M → MvPolynomial (γ ⊕ (σ ⊕ w373012 ν ζ φ δ)) ℤ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun l => v198511 D' N * X (.inr (.inl l))) fun _ => w060813 D' N)

end Data

section w738162
variable {γ σ ν ζ φ : Type} [Fintype φ] {δ : ℕ} (D' : Option φ → MvPolynomial (γ ⊕ (σ ⊕ w373012 ν ζ φ δ)) ℤ)
  (N M : Option φ → ℕ) (b' : ∀ f, Fin (M f) → MvPolynomial (γ ⊕ (σ ⊕ w373012 ν ζ φ δ)) ℤ) (c : γ → ℤ)

theorem w246305 {S : Type} [CommRing S] (x : σ ⊕ w373012 ν ζ φ δ → S) :
    w294026 c x (v198511 D' N) = x (.inr (.inr (.inl ()))) * ∏ f, w294026 c x (D' f) ^ (N f + 1) := by
  simp only [v198511, w060813, w146250, w294026, map_mul, map_prod, map_pow, eval₂Hom_X', Sum.elim_inr]

theorem w350618 {p : ℕ} [Fact p.Prime] {Ω : Type} [CommRing Ω] [IsDomain Ω] (x : w300491 p (σ ⊕ w373012 ν ζ φ δ) Ω)
    (h : (w294026 c x (v198511 D' N)).coeff 0 ≠ 0) :
    (x (.inr (.inr (.inl ())))).coeff 0 ≠ 0 ∧ ∀ f, (w294026 c x (D' f)).coeff 0 ≠ 0 := by
  have key : ∀ a : WittVector p Ω, a.coeff 0 = WittVector.constantCoeff a := fun _ => rfl
  rw [w246305, key, map_mul, map_prod] at h
  refine ⟨by rw [key]; exact left_ne_zero_of_mul h, fun f => ?_⟩
  have h2 := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul h) f (Finset.mem_univ f)
  rw [map_pow] at h2
  rw [key]
  exact ne_zero_pow (Nat.succ_ne_zero _) h2

theorem w719033 (hG : w802876) {p : ℕ} [Fact p.Prime] (n : ℕ) (hn : 0 < n) (f : Option φ)
    (Q₀ : v129527 (w357961.w080701.w702044 p) fun _ : σ => n) (K : ℝ)
    (hprime : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (w357961.w080701.w702044 p) Ω] [CharP Ω p]
      (x : w300491 p (σ ⊕ w373012 ν ζ φ δ) Ω) (r : w300491 p (Fin (M f)) Ω),
      (w294026 c x (D' f)).coeff 0 ≠ 0 → (∀ a, w294026 c x (D' f) ^ N f * r a = w294026 c x (b' f a)) →
      ∃ R' ∈ w271546 p (fun _ : Fin (M f) => n) (w357961.w080701.w702044 p) 1 K,
        ev _ _ (fun l => x (.inl l)) Q₀ = (x (w238639 f (.inr (.inr 1)))).coeff 0 ^ p ^ (n - 1) * ev _ _ r R') :
    ∃ R ∈ w271546 p (fun _ : v696134 σ φ M => n) (w357961.w080701.w702044 p) 1 K,
      w049283 p n (w294026 c X (v198511 D' N)) (fun w => w294026 c X (w136368 D' N M b' f w)) (.inr (.inr (f, .inr (.inr 1)))) Q₀ R := by
  classical
  refine w336445 hG p n hn _ _ _ Q₀ K ?_
  intro Ω _ _ _ _ x hx
  rw [w392619] at hx
  obtain ⟨-, hd⟩ := w350618 D' N c x hx
  have hu : ∀ g, IsUnit (w294026 c x (D' g)) := fun g => WittVector.isUnit_of_coeff_zero_ne_zero _ (hd g)
  let r : ∀ g, Fin (M g) → WittVector p Ω := fun g a => Ring.inverse (w294026 c x (D' g)) ^ N g * w294026 c x (b' g a)
  have hr : ∀ g a, w294026 c x (D' g) ^ N g * r g a = w294026 c x (b' g a) := fun g a => by
    simp only [r]
    rw [← mul_assoc, ← mul_pow, Ring.mul_inverse_cancel _ (hu g), one_pow, one_mul]
  obtain ⟨R', hR', hq⟩ := hprime Ω x (r f) (hd f) (hr f)
  refine ⟨rename (w270500.w405203 (fun a : Fin (M f) => (Sum.inl ⟨f, a⟩ : v696134 σ φ M)) fun _ => rfl) R',
    w270500.w682818 (φ := fun a : Fin (M f) => (Sum.inl ⟨f, a⟩ : v696134 σ φ M)) (fun _ => rfl) hR', Sum.elim (fun s => if s.1 = f then r s.1 s.2 else 0) 0, ?_, ?_⟩
  · rintro (⟨g, a⟩ | w)
    · simp only [w392619, w136368, Sum.elim_inl]
      split_ifs with hg
      · subst hg
        rw [map_mul, map_mul, map_mul, map_prod, w246305, ← Finset.mul_prod_erase _ _ (Finset.mem_univ g)]
        have h1 := hr g a
        simp only [w294026] at h1
        simp only [w294026, eval₂Hom_X', w146250, Sum.elim_inr, map_pow]
        rw [← h1]
        ring
      · simp
    · simp [w136368]
  · rw [w394340, hq]
    have e : (fun a => (Sum.elim (fun s : Σ g, Fin (M g) => if s.1 = f then r s.1 s.2 else 0) 0
        (Sum.inl ⟨f, a⟩ : v696134 σ φ M) : WittVector p Ω)) = r f := by
      funext a
      simp
    rw [e]
    rfl

theorem w367687 (hG : w802876) {p : ℕ} [Fact p.Prime] (n : ℕ) (hn : 0 < n)
    (Q₀ : v129527 (w357961.w080701.w702044 p) fun _ : σ => n) (k : ℝ) (hQ : Q₀ ∈ w271546 p _ (w357961.w080701.w702044 p) 1 k) :
    ∃ R ∈ w271546 p (fun _ : v696134 σ φ M => n) (w357961.w080701.w702044 p) 1 (k + 1),
      w049283 p n (w294026 c X (v198511 D' N)) (fun w => w294026 c X (w542889 D' N M w)) (.inr (.inl ())) Q₀ R := by
  classical
  refine w336445 hG p n hn _ _ _ Q₀ (k + 1) ?_
  intro Ω _ _ _ _ x hx
  rw [w392619] at hx
  obtain ⟨hu0, -⟩ := w350618 D' N c x hx
  have hu := WittVector.isUnit_of_coeff_zero_ne_zero _ hu0
  let v : v973332 fun _ : v696134 σ φ M => n := ⟨(Sum.inr (Sum.inr ()), 0), hn⟩
  refine ⟨rename (w270500.w405203 (fun l : σ => (Sum.inr (Sum.inl l) : v696134 σ φ M)) fun _ => rfl) Q₀ *
    X v ^ p ^ (n - 1), ?_,
    Sum.elim 0 (Sum.elim (fun l => x (.inl l)) fun _ => Ring.inverse (x (.inr (.inr (.inl ()))))), ?_, ?_⟩
  · have e : ((p ^ (n - 1) : ℕ) : ℝ) * ((1 : v696134 σ φ M → ℝ) v.1.1 * w269440 p v) = 1 := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
      simp only [w269440, v, Pi.one_apply, one_mul, Nat.cast_pow]
      field_simp
      simp only [Nat.add_sub_cancel]
      ring
    have h1 : rename (w270500.w405203 (fun l : σ => (Sum.inr (Sum.inl l) : v696134 σ φ M)) fun _ => rfl) Q₀ ∈
        w271546 p (fun _ : v696134 σ φ M => n) (w357961.w080701.w702044 p) 1 k :=
      w270500.w682818 (φ := fun l : σ => (Sum.inr (Sum.inl l) : v696134 σ φ M)) (fun _ => rfl) hQ
    have h2 : (X v ^ p ^ (n - 1) : v129527 (w357961.w080701.w702044 p) fun _ : v696134 σ φ M => n) ∈
        w271546 p (fun _ : v696134 σ φ M => n) (w357961.w080701.w702044 p) 1 (((p ^ (n - 1) : ℕ) : ℝ) * ((1 : v696134 σ φ M → ℝ) v.1.1 * w269440 p v)) :=
      w270500.w123060 (w270500.w236240 v (p ^ (n - 1)))
    have h := w294710 h1 h2
    rwa [e] at h
  · rintro (s | l | w)
    · simp [w542889]
    · simp only [w542889, Sum.elim_inr, Sum.elim_inl, w392619, map_mul]
      simp [w294026]
    · simp only [w542889, Sum.elim_inr]
      rw [w392619, w392619, w246305, w060813, map_prod]
      simp only [map_pow]
      rw [mul_comm (x _), mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]
  · have hinv : (x (.inr (.inr (.inl ())))).coeff 0 * (Ring.inverse (x (.inr (.inr (.inl ()))))).coeff 0 = 1 := by
      rw [← WittVector.mul_coeff_zero, Ring.mul_inverse_cancel _ hu, WittVector.one_coeff_zero]
    rw [map_mul, map_pow, w394340, w695311]
    simp only [v, Sum.elim_inr, Sum.elim_inl]
    rw [← mul_assoc, mul_comm (_ ^ _), mul_assoc, ← mul_pow, hinv, one_pow, mul_one]

end w738162

section w077118
variable {γ σ ν ζ φ : Type} [Fintype φ] {δ : ℕ} (D' : Option φ → MvPolynomial (γ ⊕ (σ ⊕ w373012 ν ζ φ δ)) ℤ)
  (N M : Option φ → ℕ) (b' : ∀ f, Fin (M f) → MvPolynomial (γ ⊕ (σ ⊕ w373012 ν ζ φ δ)) ℤ) (c : γ → ℤ)
  (t : σ ⊕ w373012 ν ζ φ δ → ℚ)

open Classical in
theorem w682802 (hu : t (.inr (.inr (.inl ()))) = 1) (hD : ∀ f, w294026 c t (D' f) ≠ 0) (f : Option φ)
    (s : Σ g, Fin (M g)) : w294026 c t (w136368 D' N M b' f (.inl s)) / w294026 c t (v198511 D' N) =
      if s.1 = f then w294026 c t (b' s.1 s.2) / w294026 c t (D' s.1) ^ N s.1 else 0 := by
  classical
  simp only [w136368, Sum.elim_inl]
  split_ifs with h
  · rw [w246305, hu, ← Finset.mul_prod_erase _ _ (Finset.mem_univ s.1)]
    simp only [map_mul, map_prod, map_pow, w294026, eval₂Hom_X', w146250, Sum.elim_inr, hu]
    have h1 : ∏ f' ∈ Finset.univ.erase s.1, (eval₂Hom (Int.castRingHom ℚ) (Sum.elim (fun g => (c g : ℚ)) t)) (D' f') ^ (N f' + 1) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun f' _ => pow_ne_zero _ (hD f')
    have h2 := hD s.1
    simp only [w294026] at h2
    field_simp
    ring
  · simp

theorem w275500 (hd : w294026 c t (v198511 D' N) ≠ 0) (l : σ) :
    w294026 c t (w542889 D' N M (.inr (.inl l))) / w294026 c t (v198511 D' N) = t (.inl l) := by
  simp only [w542889, Sum.elim_inr, Sum.elim_inl, map_mul]
  rw [mul_div_right_comm, div_self hd, one_mul]
  simp [w294026]

theorem w087444 (hu : t (.inr (.inr (.inl ()))) = 1) (hd : w294026 c t (v198511 D' N) ≠ 0) :
    w294026 c t (w542889 D' N M (.inr (.inr ()))) / w294026 c t (v198511 D' N) = 1 := by
  have e : w294026 c t (v198511 D' N) = w294026 c t (w060813 D' N) := by
    rw [v198511, map_mul]
    simp [w294026, w146250, hu]
  simp only [w542889, Sum.elim_inr]
  rw [e] at hd ⊢
  exact div_self hd

end w077118

theorem w579604 {p : ℕ} {ι K : Type} [CommRing K] {dep : ι → ℕ} {ω : ι → ℝ} {a b : ℝ} (hab : a ≤ b)
    {Q : v129527 K dep} (h : Q ∈ w271546 p dep K ω a) : Q ∈ w271546 p dep K ω b :=
  fun _ hm => le_trans (h hm) hab

theorem w121881 {ι : Type} {k k' Q : ℕ} {J : ℝ} {F : MvPolynomial ι ℤ} (hk : k ≤ k') (h : v665907 k Q J F) :
    v665907 k' Q J F := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨h1.trans hk, h2⟩

theorem w406695 {a J Q : ℝ} (hQ : 0 < Q) (h : Q * Real.log (max 1 a) ≤ J) : a ≤ Real.exp (J / Q) := by
  have h1 : Real.log (max 1 a) ≤ J / Q := by rw [le_div_iff₀ hQ]; linarith
  calc a ≤ max 1 a := le_max_right _ _
    _ = Real.exp (Real.log (max 1 a)) := (Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))).symm
    _ ≤ Real.exp (J / Q) := Real.exp_le_exp.2 h1

end w604970

open w604970 w357961.w560388.w846893 MvPolynomial w439130.w966260.Core in
theorem w494590 : w604970 := by
  classical
  intro w336452 w371800 w674138 w926984 w319278 w214884 w887421 δ n hn
  obtain ⟨w929975, w970366⟩ := w371800 δ n
  refine ⟨δ * (δ + 1) ^ 4 * (w929975 + 1), ?_⟩
  intro γ σ ν η ζ φ _ _ _ _ _ _ 𝒜 w568087 k hk w040182 w510964
  have hC : ∀ f : Option φ, ∃ (D' : MvPolynomial (γ ⊕ (σ ⊕ w373012 ν ζ φ δ)) ℤ) (M N : ℕ)
      (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ w373012 ν ζ φ δ)) ℤ), w117238 (w575919 𝒜 δ f) (w929975 * w568087) (w475049 w929975 w568087 k) D' N b :=
    fun f => w336452 _ _ _ (w575919 𝒜 δ f) _ _ (𝒜.monic.1.map _) fun i => (𝒜.monic.2 _ i).map _
  choose D' M N b' w632393 using hC
  have hk₂ : 0 < w475049 w929975 w568087 k := Nat.succ_pos _
  have w826622 := fun g : φ => w674138 γ σ ν η ζ φ 𝒜 δ k (w929975 * w568087) (w475049 w929975 w568087 k) (M (some g)) (N (some g)) g
    (D' (some g)) (b' (some g)) hk₂ (w632393 (some g))
  choose w772004 hF using w826622
  obtain ⟨w790517, hI⟩ := w926984 γ σ ν η ζ φ 𝒜 δ k (w929975 * w568087) (w475049 w929975 w568087 k) (M none) (N none) (D' none) (b' none) hk₂
    (w632393 none)
  let w469908 : Option (Option φ) → v696134 σ φ M → MvPolynomial (γ ⊕ (σ ⊕ w373012 ν ζ φ δ)) ℤ := fun o =>
    o.elim (w136368 D' N M b' none) fun o' => o'.elim (w542889 D' N M) fun g => w136368 D' N M b' (some g)
  let w429100 : Option (Option φ) → w373012 ν ζ φ δ := fun o =>
    o.elim (.inr (.inr (none, .inr (.inr 1)))) fun o' => o'.elim (.inr (.inl ())) fun g => .inr (.inr (some g, .inr (.inr 1)))
  let w318435 : Option (Option (Option φ) × v696134 σ φ M) → MvPolynomial (γ ⊕ (σ ⊕ w373012 ν ζ φ δ)) ℤ := fun o =>
    o.elim (v198511 D' N) fun w => w469908 w.1 w.2
  choose w818866 hS using fun i => w214884 γ (σ ⊕ w373012 ν ζ φ δ) (w318435 i)
  set k' := 2 * k + 2 * w475049 w929975 w568087 k + 2 + ∑ g, w772004 g + w790517 + ∑ i, w818866 i with hk'
  have w182318 : ∀ g, w772004 g ≤ k' := fun g => by
    have := Finset.single_le_sum (f := w772004) (fun _ _ => Nat.zero_le _) (Finset.mem_univ g); omega
  have w302204 : ∀ i, w818866 i ≤ k' := fun i => by
    have := Finset.single_le_sum (f := w818866) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i); omega
  obtain ⟨κ, hκ⟩ := w887421 σ (w373012 ν ζ φ δ) (v696134 σ φ M) (Option φ) n k' hn (by omega)
  refine ⟨κ, fun m => ?_⟩
  obtain ⟨J₀', Q', w552858⟩ := hκ m
  choose w724706 w482878 hS' using fun i => hS i Q'
  refine ⟨J₀' + 2 * k + 2 * Q' * w790517 + 1 + ∑ i, w724706 i, 2 * Q' * w790517 + 1 + ∑ i, w482878 i, ?_⟩
  intro J c t w936480 w513829 hc w903666 w125360 hD0 hsep hM hMb L _ _ _ ϑ Ps cls w τ w779677 hWs w344271 w370961 hbv hPs w077374 w145976 hyv w525928
    w169087 w365541
  set w161096 : ℝ := ((2 * Q' * w790517 + 1 + ∑ i, w482878 i : ℕ) : ℝ) with w568969
  have hJ' := w513829
  push_cast at hJ'
  have w340300 : 0 ≤ ∑ i, (w724706 i : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have w034466 : 0 ≤ ∑ i, (w482878 i : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have w254232 : (0 : ℝ) ≤ Q' * w790517 := by positivity
  have w532320 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hJ1 : 1 ≤ J := by linarith
  have w632629 : 0 ≤ J := by linarith
  have w146387 : 1 ≤ w161096 := by rw [w568969]; push_cast; linarith
  have w332728 : 0 < w161096 := by linarith
  have w159769 : ∀ z : ℤ, 0 ≤ v023688 z := fun z => Real.log_nonneg (le_max_left _ _)
  have w277847 : ∀ g, v023688 (c g) ≤ J := fun g => le_trans (le_mul_of_one_le_left (w159769 _) w146387) (hc g)
  have w403273 : ∀ i, (w482878 i : ℝ) ≤ w161096 := fun i => by
    rw [w568969]
    exact_mod_cast (by have := Finset.single_le_sum (f := w482878) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i); omega)
  have w337794 : ∀ i, (w724706 i : ℝ) ≤ J := fun i => by
    have := Finset.single_le_sum (f := fun i => (w724706 i : ℝ)) (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ i)
    linarith
  have w234599 : ∀ i g, (w482878 i : ℝ) * v023688 (c g) ≤ J := fun i g => (mul_le_mul_of_nonneg_right (w403273 i) (w159769 _)).trans (hc g)
  have w462405 : w206157 𝒜 δ k J c t L ϑ := ⟨⟨w040182, w510964⟩, ⟨hJ1, w277847, w125360⟩, ⟨w903666, hD0, hsep⟩, ⟨w779677, hWs, w344271, w370961⟩, hbv⟩
  have hY := fun g : φ => hF g J c t L ϑ (Ps.filter fun q => cls q = g) w w462405
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun q _ _ => Real.log_natCast_nonneg _).trans
      w077374) (fun q hq => by obtain ⟨hq', rfl⟩ := Finset.mem_filter.1 hq; exact w145976 q hq')
  choose w278467 w450578 w569949 w327811 w980250 using hY
  set h := J / w161096 with hh
  have w767044 : 0 ≤ h := div_nonneg w632629 w332728.le
  obtain ⟨w001217, w282582, w142303, w026284, w038656⟩ := hI J c t L ϑ τ h w462405 w767044 (fun i => w406695 w332728 (hyv i))
    (fun i => w406695 w332728 (w525928 i))
  let t' : σ ⊕ w373012 ν ζ φ δ → ℚ :=
    Sum.elim (fun l => t (.inl l)) (Sum.elim (fun l => t (.inr l)) (Sum.elim (fun _ => 1) fun s => s.1.elim w001217 w278467 s.2))
  have w031917 : t' ∘ w570199 = t := by funext l; rcases l with l | l <;> rfl
  have w861065 : ∀ f, w294026 c t' (D' f) ≠ 0 := fun f => by
    cases f with
    | none => exact (w038656 t' w031917 fun _ => rfl).1
    | some g => exact (w980250 g t' w031917 fun _ => rfl).1
  have hu : t' (.inr (.inr (.inl ()))) = 1 := rfl
  have hden : w294026 c t' (v198511 D' N) ≠ 0 := by
    rw [w246305, hu, one_mul]
    exact Finset.prod_ne_zero_iff.2 fun f _ => pow_ne_zero _ (w861065 f)
  have w546108 : 0 < 𝒜.W.natDegree := by
    rcases Nat.eq_zero_or_pos 𝒜.W.natDegree with h0 | h0
    · exfalso
      rw [Polynomial.eq_one_of_monic_natDegree_zero 𝒜.monic.1 h0] at w370961
      simp [w634623] at w370961
    · exact h0
  have w058584 : (k : ℝ) ≤ k' := by exact_mod_cast (by omega : k ≤ k')
  refine w552858 J t' (w294026 c X (v198511 D' N)) (fun o w => w294026 c X (w469908 o w)) w429100
    (fun q => if q ∈ Ps then some (cls q) else none) w936480 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hM ?_ ?_
  · linarith
  · rintro (l | l | ⟨⟩ | ⟨_ | g, v⟩)
    · exact (w125360 (.inl l)).trans (mul_le_mul_of_nonneg_right w058584 w632629)
    · exact (w125360 (.inr l)).trans (mul_le_mul_of_nonneg_right w058584 w632629)
    · show Height.logHeight₁ (1 : ℚ) ≤ _
      rw [Height.logHeight₁_one]
      positivity
    · exact (w282582 v).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : w790517 ≤ k')) w632629)
    · exact (w450578 g v).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast w182318 g) w632629)
  · exact w121881 (w302204 none) (hS' none J c (w337794 _) (w234599 _))
  · intro o w'
    exact w121881 (w302204 (some (o, w'))) (hS' (some (o, w')) J c (w337794 _) (w234599 _))
  · rw [w392619]
    exact hden
  · rintro (_ | _ | g)
    · exact w142303
    · exact one_ne_zero
    · exact w569949 g
  · intro q w'
    rw [w392619, w392619]
    by_cases hq : q ∈ Ps
    · simp only [hq, ↓reduceIte]
      rcases w' with s | l
      · show 0 ≤ padicValRat q (w294026 c t' (w136368 D' N M b' (some (cls q)) (.inl s)) / w294026 c t' (v198511 D' N))
        rw [w682802 D' N M b' c t' hu w861065]
        split_ifs with hs
        · obtain ⟨g', a⟩ := s
          simp only at hs
          subst hs
          exact (w980250 (cls q) t' w031917 fun _ => rfl).2 q (Finset.mem_filter.2 ⟨hq, rfl⟩) a
        · simp
      · show 0 ≤ padicValRat q (w294026 c t' 0 / _)
        simp
    · simp only [hq, ↓reduceIte]
      rcases w' with s | l | u
      · show 0 ≤ padicValRat q (w294026 c t' 0 / _)
        simp
      · show 0 ≤ padicValRat q (w294026 c t' (w542889 D' N M (.inr (.inl l))) / _)
        rw [w275500 D' N M c t' hden]
        exact hPs q hq l
      · show 0 ≤ padicValRat q (w294026 c t' (w542889 D' N M (.inr (.inr ()))) / _)
        rw [w087444 D' N M c t' hu hden]
        simp
  · have w188451 : 2 * ((Q' : ℝ) * w790517) ≤ w161096 := by rw [w568969]; push_cast; linarith
    have e2 : h * w161096 = J := by rw [hh]; field_simp
    have hQe : (Q' : ℝ) * (w790517 * (h + 1)) ≤ J :=         by nlinarith [mul_le_mul_of_nonneg_left w188451 w767044]
    intro w'
    rw [w392619, w392619]
    have hbound : |((w294026 c t' (w469908 none w') / w294026 c t' (v198511 D' N) : ℚ) : ℝ)| ≤ Real.exp (w790517 * (h + 1)) := by
      rcases w' with s | l
      · show |((w294026 c t' (w136368 D' N M b' none (.inl   s)) / w294026 c t' (v198511 D' N) : ℚ) : ℝ)| ≤ _
        rw [w682802 D' N M b' c t' hu w861065]
        split_ifs with hs
        · obtain ⟨g', a⟩ := s
          simp only at hs
          subst hs
          exact (w038656 t' w031917 fun _ => rfl).2          a
        · simp only [Rat.cast_zero, abs_zero]
          positivity
      · show |((w294026 c t' 0 / _ : ℚ) : ℝ)| ≤ _
        simp only [map_zero, zero_div, Rat.cast_zero,        abs_zero]
        positivity
    have hmax : max 1 |((w294026 c t' (w469908 none w')      / w294026 c t' (v198511 D' N) : ℚ) : ℝ)| ≤ Real.exp (w790517 * (h + 1)) :=
      max_le (Real.one_le_exp (by positivity)) hbound
    calc (Q' : ℝ) * Real.log (max 1 |((w294026 c t'          (w469908 none w') / w294026 c t' (v198511 D' N) : ℚ) : ℝ)|)
        ≤ Q' * (w790517 * (h + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          calc _ ≤ Real.log (Real.exp (w790517 * (h +        1))) := Real.log_le_log (by positivity) hmax
            _ = _ := Real.log_exp _
      _ ≤ J := hQe
  · have hfin : ∑ᶠ q : Nat.Primes, (padicValRat q (t' (.inr (w429100 (some (if q ∈ Ps then some (cls q) else none))))) : ℝ) *
        Real.log (q : ℕ) = ∑ q ∈ Ps, (padicValRat q (w278467 (cls q) (.inr (.inr 1))) : ℝ) * Real.log (q : ℕ) := by
      rw [finsum_eq_sum_of_support_subset _ (s := Ps) ?_]
      · refine Finset.sum_congr rfl fun q hq => ?_
        simp only [hq, ↓reduceIte]
        rfl
      · intro q hq
        rw [Function.mem_support] at hq
        by_contra hq'
        apply hq
        simp only [Finset.mem_coe] at hq'
        simp only [hq', ↓reduceIte]
        show (padicValRat q (1 : ℚ) : ℝ) * _ = 0
        simp
    rw [hfin]
    have w220495 : ∀ q ∈ Ps, (w628036 (w q) q (𝒜.v996149 c t ϑ (cls q)) - 1 -
        if 𝒜.w598983 (cls q) then ((δ * (δ + 1) ^ 4 * (w929975 + 1) : ℕ) : ℝ) * (w568087 + 1) else 0) * Real.log (q : ℕ) ≤
        (padicValRat q (w278467 (cls q) (.inr (.inr 1))) : ℝ) * Real.log (q : ℕ) := by
      intro q hq
      refine mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)
      have h1 := w327811 (cls q) q (Finset.mem_filter.2 ⟨hq, rfl⟩)
      refine le_trans ?_ h1
      have : (w046811 δ (𝒜.w598983 (cls q)) : ℝ) * (((w929975 * w568087 : ℕ) : ℝ) + 1) ≤
          if 𝒜.w598983 (cls q) then ((δ * (δ + 1) ^ 4 * (w929975 + 1) : ℕ) : ℝ) * (w568087 + 1) else 0 := by
        unfold w046811
        split_ifs
        · push_cast
          have hd : (0 : ℝ) ≤ δ * (δ + 1) ^ 4 := by positivity
          have hc0 : (0 : ℝ) ≤ w929975 := Nat.cast_nonneg _
          have w336326 : (0 : ℝ) ≤ w568087 := Nat.cast_nonneg _
          nlinarith [mul_nonneg hd hc0, mul_nonneg hd w336326]
        · simp
      push_cast at this ⊢
      linarith
    have hsum := Finset.sum_le_sum w220495
    have w478490 : 0 < ‖τ (𝒜.v996149 c t ϑ 𝒜.inf)‖ := norm_pos_iff.2 ((map_ne_zero τ).2 (hbv _))
    have w817816 : 0 < |(w001217 (.inr (.inr 1)) : ℝ)| := abs_pos.2 (by exact_mod_cast w142303)
    have w463900 : Real.log |(w001217 (.inr (.inr 1)) : ℝ)| ≤ Real.log 2 + Real.log ‖τ (𝒜.v996149 c t ϑ 𝒜.inf)‖ := by
      rw [← Real.log_mul two_ne_zero w478490.ne']
      exact Real.log_le_log w817816 w026284
    have w667311 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have w306636 : (0 : ℝ) < k := by exact_mod_cast hk
    have w053627 : 2 * (k : ℝ) ≤ k' := by exact_mod_cast (by omega : 2 * k ≤ k')
    have w506181 : 2 * (k : ℝ) ≤ J := by linarith
    have w157548 : J / k' ≤ J / (2 * k) := div_le_div_of_nonneg_left w632629 (by positivity) w053627
    have w117673 : J / (2 * k) = J / k - J / (2 * k) := by field_simp; ring
    have h1 : 1 ≤ J / (2 * k) := by rw [le_div_iff₀ (by positivity)]; linarith
    show J / k' ≤ _ - Real.log |((w001217 (.inr (.inr 1)) : ℚ) : ℝ)|
    linarith
  · exact hMb.trans (mul_le_mul_of_nonneg_right w058584 w632629)
  · intro p _ hp w729626
    obtain ⟨Q₀, R, w307765, w305288, hR⟩ := w365541 p (by omega) w729626
    have hprime : ∀ f : Option φ, ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (w357961.w080701.w702044 p) Ω] [CharP Ω p]
        (x : w300491 p (σ ⊕ w373012 ν ζ φ δ) Ω) (r : w300491 p (Fin (M f)) Ω), (w294026 c x (D' f)).coeff 0 ≠ 0 →
        (∀ a, w294026 c x (D' f) ^ N f * r a = w294026 c x (b' f a)) →
        ∃ R' ∈ w271546 p (fun _ : Fin (M f) => n) (w357961.w080701.w702044 p) 1 ((2 * w475049 w929975 w568087 k + 2 : ℕ) : ℝ),
          ev _ _ (fun l => x (.inl l)) Q₀ = (x (w238639 f (.inr (.inr 1)))).coeff 0 ^ p ^ (n - 1) * ev _ _ r R' :=
      fun f Ω _ _ _ _ x r hx hr => w970366 γ σ ν η ζ φ 𝒜 w568087 k (M f) (N f) f (D' f) (b' f) c p Ω x r Q₀
        (R (f.getD 𝒜.inf)) hn w546108 (fun i => w510964 _ i) (w632393 f) w903666 (hR _).1 (hR _).2.1 (hR _).2.2 hx hr
    have hK1 : ((2 * w475049 w929975 w568087 k + 2 : ℕ) : ℝ) ≤ k' := by exact_mod_cast (by omega : 2 * w475049 w929975 w568087 k + 2 ≤ k')
    have hK2 : (k : ℝ) + 1 ≤ k' := by exact_mod_cast (by omega : k + 1 ≤ k')
    have w394419 : ∀ o : Option (Option φ), ∃ R' ∈ w271546 p (fun _ : v696134 σ φ M => n) (w357961.w080701.w702044 p) 1 (k' : ℝ),
        w049283 p n (w294026 c X (v198511 D' N)) (fun w => w294026 c X (w469908 o w)) (w429100 o) Q₀ R' := by
      rintro (_ | _ | g)
      · obtain ⟨R', h1, h2⟩ := w719033 D' N M b' c w319278 n hn none Q₀ _ (hprime none)
        exact ⟨R', w579604 hK1 h1, h2⟩
      · obtain ⟨R', h1, h2⟩ := w367687 D' N M c w319278 n hn Q₀ k w305288
        exact ⟨R', w579604 hK2 h1, h2⟩
      · obtain ⟨R', h1, h2⟩ := w719033 D' N M b' c w319278 n hn (some g) Q₀ _ (hprime (some g))
        exact ⟨R', w579604 hK1 h1, h2⟩
    choose w259403 w015288 using w394419
    exact ⟨Q₀, w259403, w307765, w579604 w058584 w305288, w015288⟩

end w439130.w966260.Loc
