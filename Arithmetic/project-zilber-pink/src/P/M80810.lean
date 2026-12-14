import P.M75616
import P.M59550
import P.M74168
import P.M57893
import P.M70851
import P.M63646

set_option autoImplicit false
noncomputable section
namespace w175273.A
open Matrix w581521 w581521.L
open w810138 (w613553)
open w810138.w468798 (w598045 w337852)
open w228282.w468798 (w283547)
open w581521.v783488 (w052118 w925139 w919917)
open w581521.v783488.w610521 (w186820 w693447 w019932 w098551)

section
variable {p : Type} [Fintype p] [DecidableEq p]
theorem w604969 {R : Type} [CommRing R] (A b A' : Matrix p p R) (i k : p) : (A * b * A') i k = ∑ l, ∑ m, b l m * (A i l * A' m k) := by
  simp only [mul_apply, Finset.sum_mul]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
theorem w707047 {R : Type} [CommRing R] (A A' : Matrix p p R) (i l m k : p) : (A * single l m (1 : R) * A') i k = A i l * A' m k := by
  simp [w604969, single_apply, ite_and]
theorem w571440 {ι : Type} [Fintype ι] (c : ι → ℂ) (A A' : ι → Matrix p p ℂ) (b : Matrix p p ℂ) (i k : p) :
    (∑ t, c t • (A t * b * A' t - b)) i k =
      ∑ l, ∑ m, b l m * ∑ t, c t * (A t i l * A' t m k - (1 : Matrix p p ℂ) i l * (1 : Matrix p p ℂ) m k) := by
  have e := w604969 1 b 1 i k
  rw [mul_one, one_mul] at e
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, w604969, smul_eq_mul]
  simp only [e, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
    (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring))
def w277309 (A : Matrix p p ℤ) : Matrix p p ℚ := A.map Int.cast

theorem v537254 (E : w063846) {ι : Type} [Group ι] (Γ : Subgroup ι) (ρ : ι →* Matrix p p ℤ) (r : w295602 E.n ℚ →ₗ[ℚ] Matrix p p ℚ)
    (K : w295602 E.n ℝ → Matrix p p ℝ) (w575353 : Function.Injective r) (r1 : ∀ x y, r (ad E.L ℚ x *ᵥ y) = r x * r y - r y * r x)
    (r2 : ∀ (f : ℝ →ₗ[ℚ] ℚ) y, f.mapMatrix (K y) = r (f ∘ y)) {B : Set (w295602 E.n ℝ)} (h1 : B ⊆ E.X)
    (h2 : ∀ γ ∈ Γ, ∀ y ∈ B, ∃ y' ∈ B, K y' = w283547 (ρ γ) * K y * w283547 (ρ γ⁻¹))
    (h3 : ∀ y ∈ B, ∀ y' ∈ B, ∃ (s : Finset ι) (c : ι → ℝ), (∀ i ∈ s, i ∈ Γ) ∧ ∀ b,
      (K y - K y') * b - b * (K y - K y') = ∑ i ∈ s, c i • (w283547 (ρ i) * b * w283547 (ρ i⁻¹) - b)) :
    ∃ U, (∀ y ∈ B, E.w496948 U y ∧ B ⊆ E.v460018 U y) ∧ ∀ x ∈ U, ∃ (n : ℕ) (c : Fin n → ℂ) (γ : Fin n → ι), (∀ i, γ i ∈ Γ) ∧ ∀ i l m k,
      ∑ t, c t * (ρ (γ t) i l * ρ (γ t)⁻¹ m k - ρ 1 i l * ρ 1 m k) = r x i l * ρ 1 m k - ρ 1 i l * r x m k := by
  let w391106 : ι → Module.End ℚ (Matrix p p ℚ) := fun γ => LinearMap.mulLeftRight ℚ (w277309 (ρ γ), w277309 (ρ γ⁻¹))
  let T : w295602 E.n ℚ →ₗ[ℚ] Module.End ℚ (Matrix p p ℚ) := (LinearMap.mul ℚ _ - (LinearMap.mul ℚ _).flip) ∘ₗ r
  have hT : ∀ x b, T x b = r x * b - b * r x := fun _ _ => rfl
  have hc : ∀ γ b, (w391106 γ - 1) b = w277309 (ρ γ) * b * w277309 (ρ γ⁻¹) - b := fun _ _ => rfl
  have mu : ∀ A A' : Matrix p p ℤ, w277309 (A * A') = w277309 A * w277309 A' := fun _ _ => Matrix.map_mul (f := Int.castRingHom ℚ)
  have c1 : ∀ γ δ, w391106 (γ * δ) = w391106 γ * w391106 δ := fun γ δ => LinearMap.ext fun b => by
    show w277309 (ρ (γ * δ)) * b * w277309 (ρ (γ * δ)⁻¹) = w277309 (ρ γ) * (w277309 (ρ δ) * b * w277309 (ρ δ⁻¹)) * w277309 (ρ γ⁻¹)
    simp only [_root_.mul_inv_rev, map_mul, mu, mul_assoc]
  obtain ⟨𝒜, hA⟩ : ∃ 𝒜, 𝒜 = Submodule.span ℚ ((fun γ => w391106 γ - 1) '' Γ) := ⟨_, rfl⟩
  have a0 : ∀ γ ∈ Γ, w391106 γ - 1 ∈ 𝒜 := fun γ h => hA ▸ Submodule.subset_span ⟨γ, h, rfl⟩
  have a1 : 𝒜 * 𝒜 ≤ 𝒜 := by
    conv_lhs => rw [hA, Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨γ, hγ, rfl⟩, _, ⟨δ, hδ, rfl⟩, rfl⟩
    have := sub_mem (sub_mem (a0 _ (mul_mem hγ hδ)) (a0 γ hγ)) (a0 δ hδ)
    rw [c1, show w391106 γ * w391106 δ - 1 - (w391106 γ - 1) - (w391106 δ - 1) = (w391106 γ - 1) * (w391106 δ - 1) by noncomm_ring] at this
    exact this
  let q : Matrix p p ℚ →+* Matrix p p ℝ := (Rat.castHom ℝ).mapMatrix
  have q0 : ∀ A, w283547 A = q (w277309 A) := fun A => Matrix.ext fun _ _ => (Rat.cast_intCast _).symm
  have w087246 : ∀ (f : ℝ →ₗ[ℚ] ℚ) A M, f.mapMatrix (q A * M) = A * f.mapMatrix M := fun f A M => Matrix.ext fun i k =>
    (map_sum f _ Finset.univ).trans (Finset.sum_congr rfl fun j _ => w186820 f (M j k) (A i j))
  have w105579 : ∀ (f : ℝ →ₗ[ℚ] ℚ) A M, f.mapMatrix (M * q A) = f.mapMatrix M * A := fun f A M => Matrix.ext fun i k =>
    (map_sum f _ Finset.univ).trans (Finset.sum_congr rfl fun j _ => (congrArg f (mul_comm _ _)).trans
      ((w186820 f (M i j) (A j k)).trans (mul_comm _ _)))
  have w358612 : ∀ (f : ℝ →ₗ[ℚ] ℚ) (t : ℝ) A, f.mapMatrix (t • q A) = f t • A := fun f t A =>
    Matrix.ext fun i j => (congrArg f (mul_comm t (A i j))).trans ((w186820 f t _).trans (mul_comm _ _))
  have w862949 : ∀ (f : ℝ →ₗ[ℚ] ℚ) y y', r (f ∘ (y - y')) = r (f ∘ y) - r (f ∘ y') := fun f y y' =>
    (congrArg r (funext fun i => map_sub f _ _)).trans (map_sub r _ _)
  have v1 : ∀ y ∈ B, ∀ y' ∈ B, ∀ f : ℝ →ₗ[ℚ] ℚ, f ∘ (y - y') ∈ 𝒜.comap T := fun y hy y' hy' f => by
    obtain ⟨s, c, w747348, w583709⟩ := h3 y hy y' hy'
    have : T (f ∘ (y - y')) = ∑ i ∈ s, f (c i) • (w391106 i - 1) := LinearMap.ext fun b => by
      have e := congrArg f.mapMatrix (w583709 (q b))
      simp only [q0, ← map_mul, ← map_sub q, map_sub f.mapMatrix, map_sum, w087246, w105579, w358612, r2] at e
      simp only [hT, LinearMap.sum_apply, LinearMap.smul_apply, hc, w862949, e]
    rw [Submodule.mem_comap, this]
    exact sum_mem fun i hi => 𝒜.smul_mem _ (a0 _ (w747348 i hi))
  refine ⟨𝒜.comap T, fun y hy => ⟨⟨h1 hy, fun x hx x' hx' => ?_, fun x hx => w990276.2 fun f => ?_⟩,
    fun y' h => ⟨h1 h, w990276.2 (v1 _ h _ hy)⟩⟩, fun x hx => ?_⟩
  · rw [Submodule.mem_comap, show T (ad E.L ℚ x *ᵥ x') = T x * T x' - T x' * T x from LinearMap.ext fun b => by
      simp only [LinearMap.sub_apply, Module.End.mul_apply, hT, r1]
      noncomm_ring]
    exact sub_mem (a1 (Submodule.mul_mem_mul hx hx')) (a1 (Submodule.mul_mem_mul hx' hx))
  · rw [w194913, w605519]
    obtain ⟨w, w747348, w583709⟩ := (hA.le.trans (Submodule.span_le.2 (by
      rintro _ ⟨γ, hγ, rfl⟩
      obtain ⟨y', c2, w915672⟩ := h2 γ hγ y hy
      refine ⟨_, v1 _ c2 y hy f, ?_⟩
      rw [w862949, ← r2 f y', w915672, q0, q0, w105579, w087246, r2]
      rfl)) : 𝒜 ≤ ((𝒜.comap T).map r).comap (LinearMap.applyₗ (r (f ∘ y)))) hx
    exact neg_mem (w575353 (w583709.trans ((hT x _).trans (r1 x _).symm)) ▸ w747348)
  · obtain ⟨n, c, t, ht⟩ := Submodule.mem_span_set'.1 (hA.le hx)
    choose γ g1 g2 using fun i => (t i).2
    refine ⟨n, fun i => c i, γ, g1, fun i l m k => ?_⟩
    have o : w277309 (ρ 1) = 1 := (congrArg w277309 (map_one ρ)).trans (Matrix.map_one _ Int.cast_zero Int.cast_one)
    have e : ∑ t, c t • (w277309 (ρ (γ t)) * single l m 1 * w277309 (ρ (γ t)⁻¹) - w277309 (ρ 1) * single l m 1 * w277309 (ρ 1)) =
        r x * single l m 1 * w277309 (ρ 1) - w277309 (ρ 1) * single l m 1 * r x := by
      rw [o, mul_one, mul_one, one_mul, ← hT, ← ht, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun i _ => by rw [← g2]; rfl
    have e' := congrArg (fun M => ((M i k : ℚ) : ℂ)) e
    simpa only [Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, w707047, smul_eq_mul, w277309, map_apply, Rat.cast_sum, Rat.cast_mul, Rat.cast_sub,
      Rat.cast_intCast] using e'
end

theorem v113546 {D : w063846} {k : w508236 D.n} (e : D.w107538 k = k) (H : ℕ → Submodule ℂ (w427199 D.n ℂ))
    (h : ∀ a ∈ k, ∀ s, ∀ b ∈ H s, w693447 ℂ (ad D.L ℚ a) * b - b * w693447 ℂ (ad D.L ℚ a) ∈ H (s + 1)) (m : ℕ) :
    ∀ a ∈ k, ∀ s, ∀ b ∈ H s, w693447 ℂ (ad D.L ℚ a) * b - b * w693447 ℂ (ad D.L ℚ a) ∈ H (s + 1 + m) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    intro a ha s b hb
    induction e.ge ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, h1, a', h2, rfl⟩ := hx
      have := sub_mem (h a h1 _ _ (ih a' h2 s b hb)) (Nat.add_right_comm _ 1 m ▸ ih a' h2 _ _ (h a h1 s b hb))
      rw [w343292, map_sub, map_mul, map_mul]
      convert this using 1
      noncomm_ring
    | zero => rw [w611040, map_zero, zero_mul, mul_zero, sub_zero]; exact zero_mem _
    | add x y hx hy a a' => rw [w512220, map_add, add_mul, mul_add, add_sub_add_comm]; exact add_mem (a (e.le hx)) (a' (e.le hy))
    | smul t x hx a => rw [w758509, w098551, smul_mul_assoc, mul_smul_comm, ← smul_sub]; exact Submodule.smul_mem _ _ (a (e.le hx))

variable {g r : ℕ}
def wt : w613553 (g + r) → ℕ := Sum.elim (Fin.addCases (fun _ => 1) fun _ => 0) (Fin.addCases (fun _ => 1) fun _ => 2)
theorem w822195 (i : w613553 (g + r)) : (∃ i', i = Sum.map (Fin.castAdd r) (Fin.castAdd r) i' ∧ wt i = 1) ∨
    (wt i = 0 ∧ ∀ γ : w810138.w467740 (g + r), w228282.w419489 γ → ∀ l, γ.1 l i = (1 : w810138.v460876 _ ℤ) l i) ∨
      wt i = 2 ∧ ∀ γ : w810138.w467740 (g + r), w228282.w419489 γ → ∀ l, γ.1 i l = (1 : w810138.v460876 _ ℤ) i l := by
  rcases i with i | i <;> induction i using Fin.addCases with
  | left i => first | exact .inl ⟨.inl i, rfl, by simp [wt]⟩ | exact .inl ⟨.inr i, rfl, by simp [wt]⟩
  | right i => first
    | exact .inr (.inl ⟨by simp [wt], fun γ h l => by simpa [w228282.low, one_apply, Pi.single_apply] using congrFun (h i) l⟩)
    | refine .inr (.inr ⟨by simp [wt], fun γ h l => ?_⟩)
      have := congrArg (w228282.low ℤ g i ᵥ* ·) (SymplecticGroup.mem_iff'.1 γ.2)
      have e : w228282.low ℤ g i ᵥ* J (Fin (g + r)) ℤ = -Pi.single (.inr (Fin.natAdd g i)) 1 := by
        ext (k | k) <;> simp [w228282.low, J, one_apply, Pi.single_apply, eq_comm]
      simp only [← vecMul_vecMul, vecMul_transpose, h i, e, neg_vecMul, neg_inj] at this
      simpa [one_apply, Pi.single_apply, eq_comm] using congrFun this l
theorem w868492 (n : Type) {i l : w613553 (g + r)} (h : wt l ≤ wt i) : ∃ (e : ℤ) (P Q : (w613553 g ⊕ n) ⊕ Unit), (wt l < wt i → e = 0) ∧
    (∀ A : Matrix n n ℚ, fromBlocks (fromBlocks 0 0 0 A) 0 0 0 P Q = 0) ∧ ∀ γ : w810138.w467740 (g + r), w228282.w419489 γ → ∀ δ,
      γ.1 i l = e * fromBlocks (fromBlocks (w228282.w769232 γ.1) 0 0 δ) 0 0 1 P Q := by
  have k : (∀ γ : w810138.w467740 (g + r), w228282.w419489 γ → γ.1 i l = (1 : w810138.v460876 _ ℤ) i l) → _ := fun k => (⟨(1 : w810138.v460876 _ ℤ) i l, .inr (), .inr (),
    fun h => one_apply_ne fun e => h.ne' (congrArg wt e), fun _ => rfl, fun γ a _ => (k γ a).trans (mul_one _).symm⟩ :
    ∃ (e : ℤ) (P Q : (w613553 g ⊕ n) ⊕ Unit), (wt l < wt i → e = 0) ∧ (∀ A : Matrix n n ℚ, fromBlocks (fromBlocks 0 0 0 A) 0 0 0 P Q = 0) ∧
      ∀ γ : w810138.w467740 (g + r), w228282.w419489 γ → ∀ δ, γ.1 i l = e * fromBlocks (fromBlocks (w228282.w769232 γ.1) 0 0 δ) 0 0 1 P Q)
  rcases w822195 i with ⟨i, rfl, a⟩ | a | a
  · rcases w822195 l with ⟨l, rfl, b⟩ | b | b
    exacts [⟨1, .inl (.inl i), .inl (.inl l), by omega, fun _ => rfl, fun _ _ _ => (one_mul _).symm⟩, k (b.2 · · _), by omega]
  · rcases w822195 l with ⟨l, rfl, b⟩ | b | b
    exacts [by omega, k (b.2 · · _), by omega]
  · exact k (a.2 · · _)

def low {n : Type} (𝔥 : Submodule ℂ (Matrix (w613553 (g + r) ⊕ n) (w613553 (g + r) ⊕ n) ℂ)) (s : ℕ) : Submodule ℂ (Matrix n n ℂ) where
  carrier := {b | ∃ b₁, (∀ i k, wt k + 2 < wt i + s → b₁ i k = 0) ∧ fromBlocks b₁ 0 0 b ∈ 𝔥}
  zero_mem' := ⟨0, fun _ _ _ => rfl, by rw [fromBlocks_zero]; exact zero_mem _⟩
  add_mem' := fun ⟨a, h, m⟩ ⟨b, h', m'⟩ => ⟨a + b, fun i k e => by rw [Matrix.add_apply, h i k e, h' i k e, add_zero],
    by simpa only [fromBlocks_add, add_zero] using add_mem m m'⟩
  smul_mem' := fun t _ ⟨a, h, m⟩ => ⟨t • a, fun i k e => by rw [Matrix.smul_apply, h i k e, smul_zero],
    by simpa only [fromBlocks_smul, smul_zero] using 𝔥.smul_mem t m⟩
theorem w569586 (i : w613553 (g + r)) : wt i ≤ 2 := by rcases w822195 i with ⟨_, -, a⟩ | a | a <;> omega
variable {B : w892357 g}
def w277091 (b : Fin B.w878712.n → w810138.v460876 g ℤ) (F : Type) [CommRing F] :
    w295602 B.E.n F →ₗ[F] Matrix ((w613553 g ⊕ Fin B.D.n) ⊕ Unit) ((w613553 g ⊕ Fin B.D.n) ⊕ Unit) F := Fintype.linearCombination F fun i =>
  (fromBlocks (Sum.elim (fun i => fromBlocks (b i) 0 0 0) (fun i => fromBlocks 0 0 0 (B.D.L.c i)) (B.e.symm i)) 0 0 0).map Int.cast
theorem w867141 (b : Fin B.w878712.n → w810138.v460876 g ℤ) (F : Type) [CommRing F] (x x') :
    w277091 b F (w234091.v780494 B.e x x') = fromBlocks (fromBlocks (w234091.w236753.v153280 F b x) 0 0 (ad B.D.L F x')) 0 0 0 := by
  rw [w277091, Fintype.linearCombination_apply, ← B.e.sum_comp, w234091.w236753.w845736, ad]
  ext ((i | i) | i) ((k | k) | k) <;> simp [Matrix.sum_apply, w234091.v747052.w556606, w234091.v747052.w682564]

theorem w614369 (a : w481439) (x : w037870) (j : w961230) {L M : ℕ} (G : w551701 B r L M) {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ}
    {S : Set (w052118 G.w281695 d e)} {Γ} {𝔥 : Submodule ℂ (v783488.v460876 G.w281695 ℂ)} (w511153 : w925139 h S Γ) (cn : IsConnected S) (lie : w598045 𝔥)
    (w754151 : ∀ γ ∈ Γ, w337852 𝔥 (w919917 ℂ γ)) (w683382 : ∀ b ∈ 𝔥, ∃ b₁ b₂, b = fromBlocks b₁ 0 0 b₂) :
    ∃ U : w508236 B.E.n, (∀ p ∈ S, B.E.w496948 U (B.v687841 (G.v749107 p.2.1)) ∧ ∀ q ∈ S, B.v687841 (G.v749107 q.2.1) ∈ B.E.v460018 U (B.v687841 (G.v749107 p.2.1))) ∧
      ∀ k : w508236 B.D.n, B.D.w107538 k = k → (∀ a ∈ k, w234091.v780494 B.e 0 a ∈ U) → ∀ z ∈ w398963 k, fromBlocks 0 0 0 (ad B.D.L ℂ (v337716 z)) ∈ 𝔥 := by
  obtain ⟨R, r1, r2, w080042⟩ := w389500 a x j G
  obtain ⟨b, -, w457948⟩ := w234091.w236753.w326895 B.w979631
  have w686601 : ∀ p ∈ S, p.2.1 ∈ G.w281695.X := fun p hp => (w511153.mem p hp).2 1 (one_mem _)
  have eK : ∀ p ∈ S, w277091 b ℝ (B.v687841 (G.v749107 p.2.1)) = (2 : ℝ)⁻¹ • R.K p.2.1 := fun p hp => by
    rw [r2, w892357.v687841, w867141, w457948.w040329 (w228282.v918804 (G.v749107 p.2.1).1) (w686601 p hp).1.2]
    simp only [fromBlocks_smul, smul_zero, inv_smul_smul₀ (two_ne_zero' ℝ)]
  obtain ⟨U, u1, w780697⟩ := v537254 B.E Γ R.ρ (w277091 b ℚ) (w277091 b ℝ) (B := (fun p => B.v687841 (G.v749107 p.2.1)) '' S) (fun y y' e => by
      obtain ⟨y₁, y₂, rfl⟩ := w234091.v747052.w738141 B.e y
      obtain ⟨w206125, y₂', rfl⟩ := w234091.v747052.w738141 B.e y'
      simp only [w867141, fromBlocks_inj] at e
      rw [w457948.w843041 e.1.1, w304938 B.D.mem e.1.2.2.2]) (fun y y' => by
      obtain ⟨y₁, y₂, rfl⟩ := w234091.v747052.w738141 B.e y
      obtain ⟨w206125, y₂', rfl⟩ := w234091.v747052.w738141 B.e y'
      simp only [B.w938532.1, w234091.v747052.w560952, w867141, w687994, w457948.w059037, w343292, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, neg_zero,
        add_zero, mul_zero])
    (fun f y => by
      have : ∀ (t : ℝ) (n : ℤ), f (t * n) = f t * n := fun t n => by rw [mul_comm, ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul, mul_comm]
      rw [w277091, w277091, Fintype.linearCombination_apply, Fintype.linearCombination_apply, map_sum]
      exact Finset.sum_congr rfl fun i _ => Matrix.ext fun l m => this _ _)
    (by rintro _ ⟨p, hp, rfl⟩; exact (B.w938532.2.1 _ _).2 ⟨w457948.bij.1 (w686601 p hp).1.2, (G.c.bij.1 _ (w686601 p hp).2).1⟩)
    (fun γ hγ => Set.forall_mem_image.2 fun p hp => ⟨_, ⟨_, w511153.w050415 γ hγ p hp, rfl⟩, by
      rw [eK _ (w511153.w050415 γ hγ p hp), eK p hp, mul_smul_comm, smul_mul_assoc, ← w080042 γ _ (w686601 p hp)]
      rfl⟩) (Set.forall_mem_image.2 fun p hp => Set.forall_mem_image.2 fun q hq => by
      obtain ⟨s, t, w747348, w583709⟩ := v783488.w143956 v783488.w052797 v783488.w823538 (v783488.v233583 v783488.w052797 v783488.w452004 v783488.w991693 v783488.w935121 v783488.w239482) _ d e h S Γ w511153 cn _ R p hp q hq
      refine ⟨s, fun i => 2⁻¹ * t i, w747348, fun b => ?_⟩
      simp only [eK p hp, eK q hq, ← smul_sub, smul_mul_assoc, mul_smul_comm, w583709, Finset.smul_sum, smul_smul])
  refine ⟨U, fun p hp => ⟨(u1 _ ⟨p, hp, rfl⟩).1, fun q hq => (u1 _ ⟨p, hp, rfl⟩).2 ⟨q, hq, rfl⟩⟩, fun k pf hk => ?_⟩
  have step : ∀ y ∈ k, ∀ s b₁ b₂, (∀ i k, wt k + 2 < wt i + s → b₁ i k = 0) →
      (∀ a ∈ 𝔥, a * fromBlocks b₁ 0 0 b₂ - fromBlocks b₁ 0 0 b₂ * a ∈ 𝔥) →
      w693447 ℂ (ad B.D.L ℚ y) * b₂ - b₂ * w693447 ℂ (ad B.D.L ℚ y) ∈ low 𝔥 (s + 1) := fun y hy s b₁ b₂ lo w962180 => by
    obtain ⟨n, c, γ, g1, g2⟩ := w780697 _ (hk y hy)
    simp only [w867141, map_zero, r1] at g2
    refine ⟨∑ t, c t • (w810138.w468798.w154094 ℂ (γ t).1.1 * b₁ * w810138.w468798.w154094 ℂ (γ t)⁻¹.1.1 - b₁), fun i k e => ?_, ?_⟩
    · rw [w571440]
      refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun m _ => mul_eq_zero.2 (or_iff_not_imp_left.2 fun n0 => ?_)
      have n1 := mt (lo l m) n0
      have o : (1 : w810138.v460876 (g + r) ℂ) = w810138.w468798.w154094 ℂ (1 : v783488.w467740 G.w281695).1.1 := (Matrix.map_one _ Int.cast_zero Int.cast_one).symm
      have P : ∀ δ : v783488.w467740 G.w281695, w228282.w419489 δ.1.1 := fun δ => w228282.w822929 a.l δ.1.2
      simp only [o, w810138.w468798.w154094, map_apply]
      by_cases c1 : wt l < wt i
      · obtain ⟨e, _, _, d1, -, d2⟩ := w868492 Unit c1.le
        simp only [d2 _ (P _) 0, d1 c1, zero_mul, Int.cast_zero, sub_zero, mul_zero, Finset.sum_const_zero]
      by_cases c2 : wt k < wt m
      · obtain ⟨e, _, _, d1, -, d2⟩ := w868492 Unit c2.le
        simp only [d2 _ (P _) 0, d1 c2, zero_mul, Int.cast_zero, sub_zero, mul_zero, Finset.sum_const_zero]
      obtain ⟨e₁, P₁, Q₁, -, d1, d2⟩ := w868492 (Fin B.D.n) (show wt l ≤ wt i by omega)
      obtain ⟨e₂, P₂, Q₂, -, d3, w485701⟩ := w868492 (Fin B.D.n) (show wt k ≤ wt m by omega)
      have := congrArg ((e₁ * e₂ : ℂ) * ·) (g2 P₁ Q₁ P₂ Q₂)
      simp only [d1, d3, Rat.cast_zero, zero_mul, mul_zero, sub_zero, Finset.mul_sum] at this
      refine (Finset.sum_congr rfl fun t _ => ?_).trans this
      rw [d2 _ (P _) (γ t).2.1.1, w485701 _ (P _) (γ t)⁻¹.2.1.1, d2 _ (P 1) (1 : v783488.w467740 G.w281695).2.1.1, w485701 _ (P 1) (1 : v783488.w467740 G.w281695).2.1.1]
      simp only [Int.cast_mul]
      ring
    · have : w693447 ℂ (ad B.D.L ℚ y) * b₂ - b₂ * w693447 ℂ (ad B.D.L ℚ y) = ∑ t, c t • (w656176 ℂ (γ t).2.1 * b₂ * w656176 ℂ (γ t)⁻¹.2.1 - b₂) := by
        ext i k
        rw [w571440, ← mul_one (_ * b₂), ← one_mul (b₂ * _), ← mul_assoc 1, Matrix.sub_apply, w604969, w604969, ← w533388]
        simp only [← Finset.sum_sub_distrib, ← mul_sub]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => congrArg _
          (g2 (.inl (.inr i)) (.inl (.inr l)) (.inl (.inr m)) (.inl (.inr k))).symm
      convert sum_mem fun t (_ : t ∈ Finset.univ) => 𝔥.smul_mem (c t) (w754151 _ (g1 t) 𝔥 _ lie w962180)
      have s : ∀ δ : v783488.w467740 G.w281695, w919917 ℂ δ (fromBlocks b₁ 0 0 b₂) = fromBlocks (w810138.w468798.w154094 ℂ δ.1.1 * b₁ * w810138.w468798.w154094 ℂ δ⁻¹.1.1) 0 0
          (w656176 ℂ δ.2.1 * b₂ * w656176 ℂ δ⁻¹.2.1) := fun δ => by
        rw [w919917, w717387, w717387, w687994, w687994, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, smul_smul, ← Int.cast_mul, ← Units.val_mul,
          ← map_mul, ← Prod.fst_mul, inv_mul_cancel, Prod.fst_one, map_one, Units.val_one, Int.cast_one, one_smul]
      simp only [this, s]
      ext (i | i) (k | k) <;> simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, sub_self, smul_zero, Finset.sum_const_zero]
  have out : ∀ b ∈ low 𝔥 5, fromBlocks 0 0 0 b ∈ 𝔥 := fun b ⟨b₁, h1, h2⟩ =>
    (Matrix.ext fun i k => h1 i k (by have := w569586 k; omega) : b₁ = 0) ▸ h2
  have a2 : ∀ y ∈ B.D.w107538 k, w693447 ℂ (ad B.D.L ℚ y) ∈ low 𝔥 5 := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨y, hy, y', hy', rfl⟩ := hy
      rw [w343292, map_sub, map_mul, map_mul]
      refine step y hy 4 0 _ (fun _ _ _ => rfl) fun t ht => ?_
      obtain ⟨t₁, t₂, rfl⟩ := w683382 t ht
      have := out _ (neg_mem (v113546 pf (low 𝔥) (fun y hy s b ⟨b₁, h1, h2⟩ => step y hy s b₁ b h1 fun t ht => lie t ht _ h2) 4 y' hy' 0 t₂
        ⟨t₁, fun i k e => by have := w569586 i; omega, ht⟩))
      rwa [w687994, w687994, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, mul_zero, zero_mul, add_neg_cancel, add_neg_cancel,
        add_neg_cancel, ← sub_eq_add_neg, ← neg_sub]
    | zero => rw [w611040, map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [w512220, map_add]; exact add_mem ha hb
    | smul t a _ ha => rw [w758509, w098551]; exact Submodule.smul_mem _ _ ha
  refine fun z hz => out _ ?_
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨y, hy, rfl⟩ := hy
    rw [show v337716 (w729349 y) = fun i => (y i : ℂ) from funext fun _ => Complex.ofReal_ratCast _, ← w019932]
    exact a2 y (pf.ge hy)
  | zero => rw [show v337716 (0 : w295602 B.D.n ℝ) = 0 from funext fun _ => Complex.ofReal_zero, w611040]; exact zero_mem _
  | add a b _ _ ha hb => rw [show v337716 (a + b) = v337716 a + v337716 b from funext fun _ => Complex.ofReal_add _ _, w512220]; exact add_mem ha hb
  | smul t a _ ha =>
    rw [show v337716 (t • a) = (t : ℂ) • v337716 a from funext fun _ => Complex.ofReal_mul _ _, w758509]; exact Submodule.smul_mem _ _ ha
end w175273.A
