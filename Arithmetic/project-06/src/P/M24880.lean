module
public import P.M02302

@[expose] public section

noncomputable section
namespace w439130.V.v817492
open w357961 w357961.w560388.w846893 MvPolynomial NumberField Module w351061 w439130.V.w618655
    w439130.V.w618655.v477383 w439130.V.v621234
open w439130.w966260.Core (v827334)
open w439130.w966260.v542217 (w007973)
open w357961.w080701 (w702044)

private theorem w504994 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type}
    [CommRing K] (ω : ι → ℝ) : (1 : v129527 K dep) ∈ w271546 p dep K ω 0 := by
  classical
  rw [w606670]
  intro a ha
  rw [show (1 : v129527 K dep) = monomial 0 1 from rfl] at ha
  have h0 : a = 0 := Finset.mem_singleton.1 (support_monomial_subset ha)
  rw [h0, v957260, map_zero]

private theorem w579604 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
    {ω : ι → ℝ} {x y : ℝ} {Q : v129527 K dep} (hQ : Q ∈ w271546 p dep K ω x) (h : x ≤ y) :
    Q ∈ w271546 p dep K ω y :=
  w606670.2 fun b hb => (w606670.1 hQ b hb).trans h

private theorem w825008 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
    [Nontrivial K] (v : v973332 dep) :
    (X v : v129527 K dep) ∈ w271546 p dep K 1 (w269440 p v) := by
  classical
  rw [w606670]
  intro a ha
  rw [MvPolynomial.support_X, Finset.mem_singleton] at ha
  subst ha
  simp [v957260, Finsupp.weight_apply, Finsupp.sum_single_index]

private theorem w285005 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type}
    [CommRing K] {α : Type} (s : Finset α) (f : α → v129527 K dep) (g : α → ℝ) (e : α → ℕ)
    (hf : ∀ w ∈ s, f w ∈ w271546 p dep K 1 (g w)) :
    ∏ w ∈ s, f w ^ e w ∈ w271546 p dep K 1 (∑ w ∈ s, (e w : ℝ) * g w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w504994 (p := p) (dep := dep) (K := K) 1
  | insert w s hw ih =>
    rw [Finset.prod_insert hw, Finset.sum_insert hw]
    exact w294710 (w539713 (hf w (Finset.mem_insert_self _ _)) _)
      (ih fun w' hw' => hf w' (Finset.mem_insert_of_mem hw'))

private theorem w520543 {p : ℕ} [Fact p.Prime] {ι κ : Type} {dep : ι → ℕ} {w103486 : κ → ℕ}
    {K : Type} [CommRing K] (φ : v973332 dep → v129527 K w103486) (hφ : ∀ w, φ w ∈ w271546 p w103486 K 1 (w269440 p w))
    {γ : ℝ} {R : v129527 K dep} (hR : R ∈ w271546 p dep K 1 γ) : bind₁ φ R ∈ w271546 p w103486 K 1 γ := by
  classical
  rw [R.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [bind₁_monomial, ← smul_eq_C_mul]
  refine Submodule.smul_mem _ _ (w579604 (w285005 _ _ _ _ fun w _ => hφ w) ?_)
  refine le_of_eq_of_le ?_ (w606670.1 hR a ha)
  simp [v957260, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

private theorem w194685 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K S : Type} [CommRing K] [CommRing S]
    [Algebra K S] (z : w300491 p ι S) (c : K) : ev K dep z (C c) = algebraMap K S c := by
  change aeval _ (C c) = _
  exact aeval_C _ _

private theorem w601718 {p n : ℕ} [Fact p.Prime] (hn : 0 < n) :
    ((p ^ (n - 1) : ℕ) : ℝ) * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel, Nat.cast_pow, zero_add, pow_one]
  rw [← mul_div_assoc, div_eq_one_iff_eq (pow_ne_zero _ hp)]
  ring

private theorem w003377 {Φ K : Type} [Fintype Φ] [CommRing K] {G : MvPolynomial Φ K}
    {d : ℕ} (hG : G.totalDegree ≤ d) {α : Φ →₀ ℕ} (hα : α ∈ G.support) : ∑ l, α l ≤ d := by
  have h := le_totalDegree hα
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  exact h.trans hG

private def v724479 {ι : Type} {n : ℕ} (i : ι) (j : ℕ) (h : j < n) : v973332 fun _ : ι => n := ⟨(i, j), h⟩

section w112445
variable {p n : ℕ} [Fact p.Prime] (hn : 0 < n)

private theorem w651429 {ι K : Type} [CommRing K] [Nontrivial K] (i : ι) :
    (X (v724479 i 0 hn) : v129527 K fun _ : ι => n) ∈
      w271546 p (fun _ : ι => n) K 1 ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n) := by
  have e : w269440 p (v724479 i 0 hn) = (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n := by simp only [w269440, v724479]
  rw [← e]
  exact w825008 _

omit [Fact p.Prime] in
private theorem w636789 {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S]
    (z : w300491 p ι S) (i : ι) :
    ev K (fun _ : ι => n) z (X (v724479 i 0 hn)) = (z i).coeff 0 := by
  rw [w695311]
  rfl

private def v545052 {κ : Type} [Fintype κ] {K : Type} [CommRing K] (G : MvPolynomial κ K) :
    v129527 K fun _ : κ => n :=
  ∑ α ∈ G.support, C (G.coeff α) * ∏ l, X (v724479 l 0 hn) ^ α l

omit [Fact p.Prime] in
private theorem w867422 {κ : Type} [Fintype κ] {K S : Type} [CommRing K] [CommRing S]
    [Algebra K S] (G : MvPolynomial κ K) (z : w300491 p κ S) :
    ev K _ z (v545052 hn G) = aeval (fun l => (z l).coeff 0) G := by
  rw [aeval_def, eval₂_eq']
  simp only [v545052, map_sum, map_mul, map_prod, map_pow, w194685, w636789]

private theorem w627873 {κ : Type} [Fintype κ] {K : Type} [CommRing K] [Nontrivial K]
    (G : MvPolynomial κ K) (d : ℕ) (hG : G.totalDegree ≤ d) :
    v545052 hn G ^ p ^ (n - 1) ∈ w271546 p (fun _ : κ => n) K 1 d := by
  have h1 : v545052 hn G ∈
      w271546 p (fun _ : κ => n) K 1 (d * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) := by
    refine Submodule.sum_mem _ fun α hα => ?_
    rw [C_mul']
    refine Submodule.smul_mem _ _ (w579604 (w285005 Finset.univ
      (fun l => X (v724479 l 0 hn)) (fun _ => (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n) (fun l => α l)
      fun l _ => w651429 hn l) ?_)
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast w003377 hG hα) (by positivity)
  refine w579604 (w539713 h1 (p ^ (n - 1))) (le_of_eq ?_)
  rw [mul_comm (d : ℝ), ← mul_assoc, w601718 hn, one_mul]

private def w042448 {Φ ζ : Type} [Fintype Φ] {K : Type} [CommRing K] (d : ℕ)
    (G : MvPolynomial Φ K) :
    v129527 K fun _ : ζ ⊕ Option Φ => n :=
  ∑ α ∈ G.support, C (G.coeff α) * (∏ l, X (v724479 (.inr (some l)) 0 hn) ^ α l) *
    X (v724479 (.inr none) 0 hn) ^ (d - ∑ l, α l)

omit [Fact p.Prime] in
private theorem w353580 {Φ ζ : Type} [Fintype Φ] {K S : Type} [CommRing K] [CommRing S]
    [Algebra K S] (d : ℕ) (G : MvPolynomial Φ K) (z : w300491 p (ζ ⊕ Option Φ) S) :
    ev K _ z (w042448 (ζ := ζ) hn d G) = ∑ α ∈ G.support, algebraMap K S (G.coeff α) *
      (∏ l, (z (.inr (some l))).coeff 0 ^ α l) * (z (.inr none)).coeff 0 ^ (d - ∑ l, α l) := by
  simp only [w042448, map_sum, map_mul, map_prod, map_pow, w194685, w636789]

private theorem w595638 {Φ ζ : Type} [Fintype Φ] {K : Type} [CommRing K]
    [Nontrivial K] (d : ℕ) (G : MvPolynomial Φ K) (hG : G.totalDegree ≤ d) :
    w042448 (ζ := ζ) hn d G ^ p ^ (n - 1) ∈ w271546 p (fun _ : ζ ⊕ Option Φ => n) K 1 d := by
  have h1 : w042448 (ζ := ζ) hn d G ∈
      w271546 p (fun _ : ζ ⊕ Option Φ => n) K 1 (d * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) := by
    refine Submodule.sum_mem _ fun α hα => ?_
    have hs := w003377 hG hα
    have hP := w285005 (p := p) Finset.univ
      (fun l => (X (v724479 (ι := ζ ⊕ Option Φ) (.inr (some l)) 0 hn) :
        v129527 K fun _ : ζ ⊕ Option Φ => n))
      (fun _ => (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n) (fun l => α l)
      fun l _ => w651429 (p := p) hn _
    have hX := w539713 (w651429 (p := p) (K := K) (ι := ζ ⊕ Option Φ) hn (.inr none))
      (d - ∑ l, α l)
    have w769764 := w294710 hP hX
    rw [mul_assoc, C_mul']
    refine Submodule.smul_mem _ _ (w579604 w769764 (le_of_eq ?_))
    have e : ((d - ∑ l, α l : ℕ) : ℝ) = d - ∑ l, (α l : ℝ) := by
      rw [Nat.cast_sub hs]
      push_cast
      ring
    rw [e, ← Finset.sum_mul]
    ring
  refine w579604 (w539713 h1 (p ^ (n - 1))) (le_of_eq ?_)
  rw [mul_comm (d : ℝ), ← mul_assoc, w601718 hn, one_mul]

end w112445

private theorem w188568 {Φ K S : Type} [Fintype Φ] [CommRing K] [CommRing S] [Algebra K S]
    (G : MvPolynomial Φ K) (d : ℕ) (hG : G.totalDegree ≤ d) (x : Φ → S) (a t : S)
    (hat : a * t = 1) :
    a ^ d * ∑ α ∈ G.support,
      algebraMap K S (G.coeff α) * (∏ l, (x l * t) ^ α l) * t ^ (d - ∑ l, α l) = aeval x G := by
  rw [aeval_def, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hs := w003377 hG hα
  have ht : t ^ (∑ l, α l) * t ^ (d - ∑ l, α l) = t ^ d := by rw [← pow_add, Nat.add_sub_cancel' hs]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  calc _ = algebraMap K S (G.coeff α) * (∏ l, x l ^ α l) *
        (t ^ (∑ l, α l) * t ^ (d - ∑ l, α l)) * a ^ d := by ring
    _ = _ := by rw [ht, mul_assoc _ (t ^ d), ← mul_pow, mul_comm t a, hat, one_pow, mul_one]

private def w648115 {ζ Φ : Type} {n : ℕ} (K : Type) [CommRing K] (R : v129527 K fun _ : ζ => n) :
    v129527 K fun _ : ζ ⊕ Option Φ => n :=
  bind₁ (fun w : v973332 (fun _ : ζ => n) => X (v724479 (.inl w.1.1) w.1.2 w.2)) R

private theorem w370592 {ζ Φ : Type} {p n : ℕ} {K S : Type} [CommRing K] [CommRing S]
    [Algebra K S] (z : w300491 p (ζ ⊕ Option Φ) S) (R : v129527 K fun _ : ζ => n) :
    ev K _ z (w648115 (Φ := Φ) K R) = ev K _ (fun i => z (.inl i)) R := by
  change aeval _ (bind₁ _ R) = aeval _ R
  rw [aeval_bind₁]
  congr 2
  funext w
  exact aeval_X _ _

private theorem w178459 {ζ Φ : Type} {p n : ℕ} [Fact p.Prime] {K : Type} [CommRing K]
    [Nontrivial K] {γ : ℝ} {R : v129527 K fun _ : ζ => n} (hR : R ∈ w271546 p _ K 1 γ) :
    w648115 (Φ := Φ) K R ∈ w271546 p (fun _ : ζ ⊕ Option Φ => n) K 1 γ := by
  refine w520543 _ (fun w => ?_) hR
  have e : w269440 p (v724479 (ι := ζ ⊕ Option Φ) (n := n) (.inl w.1.1) w.1.2 w.2) = w269440 p w := by
    simp only [w269440, v724479]
  rw [← e]
  exact w825008 _

section w641241
variable {Φ η ψ ζ : Type} [Fintype η] (𝒞 : v995985 Φ η ψ ζ)

private def w175851 {R : Type} [CommRing R] (y : Φ ⊕ η ⊕ η → R) (e : η → ℤ) : R :=
  ∏ j, y (.inr (.inl j)) ^ (e j).toNat * y (.inr (.inr j)) ^ (-e j).toNat

private def w188173 {R : Type} [CommRing R] (y : Φ ⊕ η ⊕ η → R) (μ : Φ × (η → ℤ)) : R :=
  y (.inl μ.1) * w175851 y μ.2

private def w582878 {R : Type} [CommRing R] (b D : ℕ) (y : Φ ⊕ η ⊕ η → R) (f : ψ × Φ) : R :=
  w188173 y (𝒞.β f.1) ^ b * y (.inl f.2) ^ D

private def w924377 {R : Type} [CommRing R] (inv : Φ → Φ) (y : Φ ⊕ η ⊕ η → R) (f : ψ × Φ) :
    ζ ⊕ Option Φ → R :=
  Sum.elim (fun i => (𝒞.z f.1 i).elim 0 (w188173 y)) fun o =>
    o.elim 1 (fun l => y (.inl l)) * y (.inl (inv f.2))

private theorem w881014 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R')
    (y : Φ ⊕ η ⊕ η → R) (e : η → ℤ) : φ (w175851 y e) = w175851 (fun l => φ (y l)) e := by
  simp only [w175851, map_prod, map_mul, map_pow]

private theorem w708782 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R')
    (y : Φ ⊕ η ⊕ η → R) (μ : Φ × (η → ℤ)) : φ (w188173 y μ) = w188173 (fun l => φ (y l)) μ := by
  simp only [w188173, map_mul, w881014]

private theorem w140991 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (b D : ℕ)
    (y : Φ ⊕ η ⊕ η → R) (f : ψ × Φ) :
    φ (w582878 𝒞 b D y f) = w582878 𝒞 b D (fun l => φ (y l)) f := by
  simp only [w582878, map_mul, map_pow, w708782]

private theorem w453994 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (inv : Φ → Φ)
    (y : Φ ⊕ η ⊕ η → R) (f : ψ × Φ) (i : ζ ⊕ Option Φ) :
    φ (w924377 𝒞 inv y f i) = w924377 𝒞 inv (fun l => φ (y l)) f i := by
  rcases i with i | (_ | l)
  · cases h : 𝒞.z f.1 i <;> simp [w924377, h, w708782]
  · simp [w924377]
  · simp [w924377]

private theorem w800350 {W : Type} [CommRing W] (v : Φ → W) (u : η → Wˣ) (e : η → ℤ) :
    w175851 (Sum.elim v (Sum.elim (fun j => (u j : W)) fun j => ((u j)⁻¹ : Wˣ))) e =
      ((∏ j, u j ^ e j : Wˣ) : W) := by
  rw [Units.coe_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [Sum.elim_inr, Sum.elim_inl]
  conv_rhs => rw [← Int.toNat_sub_toNat_neg (e j)]
  rw [zpow_sub, zpow_natCast, zpow_natCast, ← inv_pow, Units.val_mul, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val]

private theorem w974662 {W : Type} [CommRing W] (b D : ℕ) (v : Φ → W) (u : η → Wˣ)
    (f : ψ × Φ) :
    w582878 𝒞 b D (Sum.elim v (Sum.elim (fun j => (u j : W)) fun j => ((u j)⁻¹ : Wˣ))) f =
      𝒞.w734346 b D v u f := by
  simp only [w582878, w188173, w800350, Sum.elim_inl, v995985.w734346, v995985.w464261,
    w864373]

private theorem w220006 {W : Type} [CommRing W] (inv : Φ → Φ) (v : Φ → W) (u : η → Wˣ)
    (f : ψ × Φ) :
    w924377 𝒞 inv (Sum.elim v (Sum.elim (fun j => (u j : W)) fun j => ((u j)⁻¹ : Wˣ))) f =
      𝒞.w553362 inv v u f := by
  have hm : w188173 (Sum.elim v (Sum.elim (fun j => (u j : W)) fun j => ((u j)⁻¹ : Wˣ))) =
      w864373 v u :=
    funext fun μ => by simp only [w188173, w800350, Sum.elim_inl, w864373]
  funext i
  rcases i with i | o
  · simp only [w924377, v995985.w553362, v995985.v493246, Sum.elim_inl, hm]
  · simp only [w924377, v995985.w553362, Sum.elim_inr, Sum.elim_inl]

end w641241

private theorem w843271 {γ A B : Type} [CommRing A] [CommRing B]
    {I : Ideal (MvPolynomial γ ℤ)} (φ : A →+* B) {c : γ → A} (hc : w094771 I c) :
    w094771 I fun g => φ (c g) := by
  intro g hg
  have e := comp_aeval_apply (f := c) φ.toIntAlgHom g
  rw [hc g hg, map_zero] at e
  exact e.symm

private theorem w281813 {γ Φ : Type} {s : ℕ} {𝓜 : v827334 γ s Φ Unit}
    {I : Ideal (MvPolynomial γ ℤ)} (hM : w072041 𝓜 I) {p : ℕ} [Fact p.Prime]
    {c : γ → WittVector p (w702044 p)} (hc : w094771 I c) {S : Type} [CommRing S] [Algebra (w702044 p) S]
    {T : w300491 p (Fin s) S} {Θ : WittVector p S} {v : w300491 p Φ S} (h : w281707 𝓜 p c T Θ v) (l : Φ) :
    (v l).coeff 0 * (v (𝓜.inv l)).coeff 0 = 1 := by
  have e := (hM (WittVector p S) _ T Θ v
    (w843271 (WittVector.map (algebraMap (w702044 p) S)) hc) h.1 h.2.1 h.2.2).2.1 l
  rw [← WittVector.mul_coeff_zero, e, WittVector.one_coeff_zero]

private theorem w566335 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]
    (x y : WittVector p S) (b D : ℕ) : (x ^ b * y ^ D).coeff 0 = x.coeff 0 ^ b * y.coeff 0 ^ D := by
  simp only [← WittVector.constantCoeff_apply, map_mul, map_pow]

private theorem w089785 {p n : ℕ} [Fact p.Prime] (hn : 0 < n) {S : Type}
    [CommRing S] {x y : WittVector p S} (h : WittVector.truncate n x = WittVector.truncate n y) :
    x.coeff 0 = y.coeff 0 := by
  have := congrArg (fun t => TruncatedWittVector.coeff ⟨0, hn⟩ t) h
  simpa [WittVector.coeff_truncate] using this

theorem w621926 : w391134 := by
  intro hComp w148780 γ Φ η ψ ζ _ _ _ s 𝓜 I 𝒞 n g k b hV hn p _ c hc w707638
  classical
  obtain ⟨m, w304350, hF, hA, w062698, w052507, vr, Γ, hrep, hcov⟩ := hComp γ Φ s 𝓜 I n g hV hn p c hc
  have hM : w072041 𝓜 I := hV.1
  have w190203 : p ^ (n - 1) ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  unfold w037331 at w707638
  choose Q hQ using fun i => w707638 (w304350 i) (w062698 i) (w052507 i) (vr i) (hrep i).1 (hrep i).2.1
  choose R hR using fun i f => (hQ i).2.2 f
  let P : w007973 (w702044 p) n Φ := ∑ j, v545052 hn (Γ j) ^ p ^ (n - 1) * Q j ^ b
  let w358701 : ψ × Φ → v129527 (w702044 p) fun _ : ζ ⊕ Option Φ => n := fun f =>
    ∑ j, w042448 (ζ := ζ) hn (2 * g) (Γ j) ^ p ^ (n - 1) *
      w648115 (Φ := Φ) (w702044 p) (R j f.1) ^ b
  have hPdeg : P ∈ w271546 p (fun _ : Φ => n) (w702044 p) 1 ((b * k + 2 * g : ℕ) : ℝ) :=
    Submodule.sum_mem _ fun j _ => w579604 (w294710
      (w627873 hn (Γ j) (2 * g) (hrep j).2.2.1) (w539713 (hQ j).1 b))
      (le_of_eq (by push_cast; ring))
  have w914978 : ∀ f, w358701 f ∈
      w271546 p (fun _ : ζ ⊕ Option Φ => n) (w702044 p) 1 ((b * k + 2 * g : ℕ) : ℝ) := fun f =>
    Submodule.sum_mem _ fun j _ => w579604 (w294710
      (w595638 hn (2 * g) (Γ j) (hrep j).2.2.1)
      (w539713 (w178459 (hR j f.1).1) b)) (le_of_eq (by push_cast; ring))
  have w239979 : ∀ {S : Type} [CommRing S] [Algebra (w702044 p) S] (v : w300491 p Φ S), ev (w702044 p) _ v P =
      ∑ j, aeval (fun l => (v l).coeff 0) (Γ j) ^ p ^ (n - 1) * ev (w702044 p) _ v (Q j) ^ b := by
    intro S _ _ v
    simp only [P, map_sum, map_mul, map_pow, w867422]
  have w077583 : ∀ i, ev (w702044 p) _ (vr i) P =
      aeval (fun l => (vr i l).coeff 0) (Γ i) ^ p ^ (n - 1) * ev (w702044 p) _ (vr i) (Q i) ^ b := by
    intro i
    rw [w239979, Finset.sum_eq_single i]
    · intro j _ hj
      have h0 : aeval (fun l => (vr i l).coeff 0) (Γ j) = 0 := by
        by_contra h
        exact hj (((hrep j).2.2.2 i).1 h)
      rw [h0, zero_pow w190203, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ i) h
  have w369114 : ∀ i, ev (w702044 p) _ (vr i) P ≠ 0 := fun i => by
    rw [w077583]
    exact mul_ne_zero (pow_ne_zero _ (((hrep i).2.2.2 i).2 rfl)) (pow_ne_zero _ (hQ i).2.1)
  have w592256 : ∀ (Ω' : Type) [Field Ω'] [Algebra (w702044 p) Ω'] (v' : w300491 p Φ Ω') (i : Fin m)
      (χ : w304350 i →ₐ[w702044 p] Ω'), (∀ f, ∀ j < n, χ ((vr i f).coeff j) = (v' f).coeff j) →
      ∀ l, WittVector.truncate n (WittVector.map (χ : w304350 i →+* Ω') (vr i l)) =
        WittVector.truncate n (v' l) := by
    intro Ω' _ _ v' i χ hχ l
    refine TruncatedWittVector.ext fun j => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff]
    exact hχ l j j.2
  have w407867 : w000643 𝓜 p n c P := by
    intro Ω' _ _ T' w223361 v' hW hinj
    obtain ⟨i, χ, hχ⟩ := hcov Ω' T' w223361 v' hW hinj
    have hz : ev (w702044 p) (fun _ : Φ => n) (w300491.map (χ : w304350 i →+* Ω') (vr i)) = ev (w702044 p) _ v' :=
      w480998 fun l => w592256 Ω' v' i χ hχ l
    rw [← hz, ← w968919]
    exact (map_ne_zero_iff χ (RingHom.injective (χ : w304350 i →+* Ω'))).2 (w369114 i)
  let U := w317477 p (fun _ : Φ ⊕ η ⊕ η => n) (w702044 p)
  let Diff : ψ × Φ → w007973 (w702044 p) n (Φ ⊕ η ⊕ η) := fun f =>
    ev (w702044 p) (fun _ : Φ => n) (fun l => U (.inl l)) P -
      (w582878 𝒞 b (2 * g) U f).coeff 0 ^ p ^ (n - 1) * ev (w702044 p) _ (w924377 𝒞 𝓜.inv U f) (w358701 f)
  have w782524 : ∀ f {S : Type} [CommRing S] [Algebra (w702044 p) S] (x : w300491 p (Φ ⊕ η ⊕ η) S),
      ev (w702044 p) _ x (Diff f) = ev (w702044 p) _ (fun l => x (.inl l)) P -
        (w582878 𝒞 b (2 * g) x f).coeff 0 ^ p ^ (n - 1) *
          ev (w702044 p) _ (w924377 𝒞 𝓜.inv x f) (w358701 f) := by
    intro f S _ _ x
    set φ := ev (w702044 p) (fun _ : Φ ⊕ η ⊕ η => n) x with hφ
    have hU : ∀ l, WittVector.truncate n
        (WittVector.map (φ : w007973 (w702044 p) n (Φ ⊕ η ⊕ η) →+* S) (U l)) = WittVector.truncate n (x l) :=
      fun l => w920867 (dep := fun _ : Φ ⊕ η ⊕ η => n) (K := w702044 p) x l
    have h1 : φ (ev (w702044 p) (fun _ : Φ => n) (fun l => U (.inl l)) P) =
        ev (w702044 p) _ (fun l => x (.inl l)) P := by
      rw [w968919]
      exact DFunLike.congr_fun (w480998 fun l => hU (.inl l)) P
    have h2 : φ ((w582878 𝒞 b (2 * g) U f).coeff 0) = (w582878 𝒞 b (2 * g) x f).coeff 0 := by
      have e1 := WittVector.map_coeff (φ : w007973 (w702044 p) n (Φ ⊕ η ⊕ η) →+* S)
        (w582878 𝒞 b (2 * g) U f) 0
      rw [RingHom.coe_coe] at e1
      rw [← e1, w140991]
      refine w089785 hn ?_
      rw [w140991 𝒞 (WittVector.truncate n), w140991 𝒞 (WittVector.truncate n)]
      simp only [hU]
    have h3 : φ (ev (w702044 p) _ (w924377 𝒞 𝓜.inv U f) (w358701 f)) =
        ev (w702044 p) _ (w924377 𝒞 𝓜.inv x f) (w358701 f) := by
      rw [w968919]
      refine DFunLike.congr_fun (w480998 fun i => ?_) (w358701 f)
      change WittVector.truncate n (WittVector.map _ (w924377 𝒞 𝓜.inv U f i)) = _
      rw [w453994, w453994 𝒞 (WittVector.truncate n),
        w453994 𝒞 (WittVector.truncate n)]
      simp only [hU]
    simp only [Diff, map_sub, map_mul, map_pow, h1, h2, h3]
  refine ⟨P, hPdeg, w407867, fun f => ⟨w358701 f, w914978 f, ?_⟩⟩
  intro S _ _ T Θ v u hW
  have hgen : ∀ (Ω' : Type) [Field Ω'] [Algebra (w702044 p) Ω'] T' w223361 (v' : w300491 p Φ Ω')
      (u' : η → (WittVector p Ω')ˣ), w281707 𝓜 p c T' w223361 v' →
      Function.Injective (ev (w702044 p) (fun _ : Fin s => n) T') → ev (w702044 p) _ (Sum.elim v'
        (Sum.elim (fun j => u' j) fun j => ((u' j)⁻¹ : (WittVector p Ω')ˣ))) (Diff f) = 0 := by
    intro Ω' _ _ T' w223361 v' u' hW' hinj
    obtain ⟨i, χ, hχ⟩ := hcov Ω' T' w223361 v' hW' hinj
    let _ : Algebra (w304350 i) Ω' := (χ : w304350 i →+* Ω').toAlgebra
    have : IsScalarTower (w702044 p) (w304350 i) Ω' :=
      IsScalarTower.of_algebraMap_eq fun a => (χ.commutes a).symm
    have hx : ev (w702044 p) (fun _ : Φ ⊕ η ⊕ η => n) (Sum.elim v'
        (Sum.elim (fun j => (u' j : WittVector p Ω')) fun j => ((u' j)⁻¹ : (WittVector p Ω')ˣ))) =
        ev (w702044 p) _ (Sum.elim (w300491.map (algebraMap (w304350 i) Ω') (vr i)) (Sum.elim
          (fun j => (u' j : WittVector p Ω')) fun j => ((u' j)⁻¹ : (WittVector p Ω')ˣ))) := by
      refine w480998 fun l => ?_
      rcases l with l | l
      · exact (w592256 Ω' v' i χ hχ l).symm
      · rfl
    rw [hx, w782524, sub_eq_zero, w974662, w220006]
    simp only [Sum.elim_inl]
    have w884287 : ∀ l, (w300491.map (algebraMap (w304350 i) Ω') (vr i) l).coeff 0 =
        algebraMap (w304350 i) Ω' ((vr i l).coeff 0) := fun l => WittVector.map_coeff _ _ _
    have hinv : (w300491.map (algebraMap (w304350 i) Ω') (vr i) f.2).coeff 0 *
        (w300491.map (algebraMap (w304350 i) Ω') (vr i) (𝓜.inv f.2)).coeff 0 = 1 := by
      rw [w884287, w884287, ← map_mul, w281813 hM hc (hrep i).1, map_one]
    have hΓ : ∀ j, aeval (fun l => (w300491.map (algebraMap (w304350 i) Ω') (vr i) l).coeff 0) (Γ j) =
        algebraMap (w304350 i) Ω' (aeval (fun l => (vr i l).coeff 0) (Γ j)) := fun j => by
      simp only [w884287]
      exact aeval_algebraMap_apply Ω' (fun l => (vr i l).coeff 0) (Γ j)
    rw [w239979, v995985.w734346, w566335]
    simp only [w358701, map_sum, map_mul, map_pow, w353580, w370592, Finset.mul_sum,
      v995985.w553362, Sum.elim_inr, Sum.elim_inl, Option.elim, WittVector.mul_coeff_zero, one_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show ∀ (a y H R : Ω'), (a ^ b * y ^ (2 * g)) ^ p ^ (n - 1) * (H ^ p ^ (n - 1) * R ^ b) =
        (y ^ (2 * g) * H) ^ p ^ (n - 1) * (a ^ p ^ (n - 1) * R) ^ b from fun a y H R => by ring,
      w188568 (Γ j) (2 * g) (hrep j).2.2.1 _ _ _ hinv]
    by_cases hj : j = i
    · subst hj
      have e : ev (w702044 p) _ (w300491.map (algebraMap (w304350 j) Ω') (vr j)) (Q j) =
          algebraMap (w304350 j) Ω' (ev (w702044 p) _ (vr j) (Q j)) :=
        (w968919 (IsScalarTower.toAlgHom (w702044 p) (w304350 j) Ω') (vr j) (Q j)).symm
      rw [e, (hR j f.1).2 Ω' u', w011551]
    · have h0 : aeval (fun l => (vr i l).coeff 0) (Γ j) = 0 := by
        by_contra h
        exact hj (((hrep j).2.2.2 i).1 h)
      rw [hΓ j, h0, map_zero, zero_pow w190203, zero_mul, zero_mul]
  have hz := w148780 γ Φ η s 𝓜 I hM p n c (Diff f) hc hn hgen S T Θ v u hW
  rw [w782524, sub_eq_zero, w974662, w220006] at hz
  simp only [Sum.elim_inl] at hz
  rw [w011551]
  exact hz

end w439130.V.v817492
