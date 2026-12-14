import P.M37232
import P.M89277
import P.M43306
import P.M85187
import P.M22477
import P.M35889
import P.M55655
import P.M89282
import P.M06148
import P.M65118
set_option autoImplicit false
noncomputable section
section
open Matrix
namespace w810138.w527224
theorem w281044 : w032418 := by
  intro p _ R₀ hR hg₀
  refine ⟨2 * Fintype.card p ^ 2 + 4 * Fintype.card p + 1, (by
    have w277002 := fun j => w299695.Le.v570375 (j := j) (w299695.w718892 0 hg₀)
    refine w299695.up (w299695.v791119 (k := 0) hR ?_)
    repeat' first
      | with_reducible exact w277002 _
      | with_reducible apply w299695.Le.add
      | with_reducible apply w299695.Le.mul
      | with_reducible apply w299695.Le.pow
      | with_reducible apply w299695.Le.v576702
      | with_reducible apply w299695.Le.max
      | with_reducible apply w299695.w090616.v365686
      | with_reducible apply w299695.w090616.v508012
      | with_reducible apply w299695.w090616.add
      | with_reducible apply w299695.w090616.mul
      | with_reducible apply w299695.w090616.pow
      | with_reducible apply w299695.w090616.max
      | with_reducible apply w299695.Le.w525027
      | with_reducible apply w299695.Le.w109297
      | (apply w299695.Le.v458496; decide)
      | (apply w299695.w090616.v458496; norm_num; done)), fun B hB => ?_⟩
  set P := Fintype.card p with hP
  have hB1 : (1 : ℝ) ≤ B := by linarith
  have w982678 : (P : ℝ) + 1 ≤ B ^ P := by
    have h1 : ((P + 1 : ℕ) : ℝ) ≤ ((2 ^ P : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self (n := P)
    push_cast at h1
    exact h1.trans (pow_le_pow_left₀ (by norm_num) hB P)
  have hfac : ∀ n ≤ P, (n.factorial : ℝ) ≤ B ^ (P * P) := fun n hn => by
    have h1 : (n.factorial : ℝ) ≤ (P : ℝ) ^ P := by
      exact_mod_cast (Nat.factorial_le hn).trans (Nat.factorial_le_pow P)
    calc (n.factorial : ℝ) ≤ (P : ℝ) ^ P := h1
      _ ≤ (B ^ P) ^ P := pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) P
      _ = B ^ (P * P) := by rw [← pow_mul]
  have hb1 : (1 : ℝ) ≤ (P : ℝ) * B ^ 2 + 1 := by
    have : (0 : ℝ) ≤ (P : ℝ) * B ^ 2 := by positivity
    linarith
  have w462571 : ∀ n ≤ P, ((P : ℝ) * B ^ 2 + 1) ^ n ≤ B ^ (P * (P + 2)) := fun n hn => by
    have w347809 : (1 : ℝ) ≤ B ^ 2 := one_le_pow₀ hB1
    have h1 : (P : ℝ) * B ^ 2 + 1 ≤ B ^ (P + 2) := by
      rw [pow_add]; nlinarith
    calc ((P : ℝ) * B ^ 2 + 1) ^ n ≤ ((P : ℝ) * B ^ 2 + 1) ^ P := pow_le_pow_right₀ hb1 hn
      _ ≤ (B ^ (P + 2)) ^ P := pow_le_pow_left₀ (by linarith) h1 P
      _ = B ^ (P * (P + 2)) := by rw [← pow_mul, mul_comm]
  constructor
  · intro n x hx hli t μ ht i
    have w683593 : n ≤ P := by
      have := hli.fintype_card_le_finrank
      simpa [Module.finrank_fintype_fun_eq_card] using this
    have hp : Nonempty p := by
      rw [← Fintype.card_pos_iff, ← hP]; have := i.2; omega
    obtain ⟨a⟩ := hp
    have hμ : 0 ≤ μ := (abs_nonneg _).trans (ht a)
    have h := w995496 B hB1 x hx hli t μ ht i
    have hn' : (n : ℝ) ≤ B ^ P := by
      have : (n : ℝ) ≤ P := by exact_mod_cast w683593
      linarith
    have hP' : (P : ℝ) ≤ B ^ P := by linarith
    refine h.trans ?_
    calc ((n : ℝ) * (n.factorial * ((P : ℝ) * B ^ 2 + 1) ^ n)) * ((P : ℝ) * B * μ)
        ≤ (B ^ P * (B ^ (P * P) * B ^ (P * (P + 2)))) * (B ^ P * B * μ) := by
          gcongr
          · exact hfac n w683593
          · exact w462571 n w683593
      _ = B ^ (2 * P ^ 2 + 4 * P + 1) * μ := by
          rw [← pow_succ, ← pow_add, ← pow_add, ← mul_assoc, ← pow_add]
          congr 2
          ring
  · intro s hs
    obtain ⟨Δ, hΔ, w484094, w398841⟩ := w103660 B hB1 s hs
    refine ⟨Δ, hΔ, w484094.trans ?_, w398841⟩
    calc (P.factorial : ℝ) * ((P : ℝ) * B ^ 2 + 1) ^ P ≤ B ^ (P * P) * B ^ (P * (P + 2)) :=
          mul_le_mul (hfac P le_rfl) (w462571 P le_rfl) (by positivity) (by positivity)
      _ = B ^ (P * P + P * (P + 2)) := (pow_add _ _ _).symm
      _ ≤ B ^ (2 * P ^ 2 + 4 * P + 1) := pow_le_pow_right₀ hB1 (by nlinarith)
end w810138.w527224
end

section
namespace w810138.w527224
open Matrix Complex Filter Topology Metric
open w810138.w468798 (w768082 w541248 sym w074208 w624951 w177209 w990159 w154094 w919917 v996760 w052118 w468274 w925139 v017302 w927159 v645707)
open MvPolynomial (eval)
theorem w900886 : w184742 → w032418 → w371646 := by
  classical
  intro pos gram g R₀ hR hg₀
  let p := (w613553 g × w613553 g) × (w613553 g × w613553 g)
  have b₀ : Fintype.card p ≤ w299695.E 1 R₀ := w299695.w938564 hR (w299695.Le.w109297 (w299695.Le.v570375 hg₀))
  obtain ⟨c₀, b₁, hc₀⟩ := gram p _ (hR.E 1) b₀
  rw [w299695.w579519] at b₁
  refine ⟨(Fintype.card p + 1) * Fintype.card p + 1 + c₀ + Fintype.card p, (by
    have w277002 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 2) b₀)
    have w747348 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 2) b₁)
    refine w299695.up (w299695.v791119 (k := 2) hR ?_)
    repeat' first
      | with_reducible exact w277002 _
      | with_reducible exact w747348 _
      | with_reducible apply w299695.Le.add
      | with_reducible apply w299695.Le.mul
      | with_reducible apply w299695.Le.pow
      | with_reducible apply w299695.Le.v576702
      | with_reducible apply w299695.Le.max
      | with_reducible apply w299695.w090616.v365686
      | with_reducible apply w299695.w090616.v508012
      | with_reducible apply w299695.w090616.add
      | with_reducible apply w299695.w090616.mul
      | with_reducible apply w299695.w090616.pow
      | with_reducible apply w299695.w090616.max
      | with_reducible apply w299695.Le.w525027
      | with_reducible apply w299695.Le.w109297
      | (apply w299695.Le.v458496; decide)
      | (apply w299695.w090616.v458496; norm_num; done)), fun G _ y A K B hA hy hB hb => ?_⟩
  let u : w662671 g ℤ →+ (p → ℤ) := AddMonoidHom.mk' (fun z x => z x.1 x.2) fun _ _ => rfl
  let u' : (p → ℤ) →+ w662671 g ℤ := AddMonoidHom.mk' (fun z => Matrix.of fun a b => z (a, b)) fun _ _ => rfl
  have hu : ∀ z, u' (u z) = z := fun _ => rfl
  have hy' : w619806 fun γ => u (y γ) := by
    intro γ
    obtain ⟨M, hM⟩ := hy γ
    refine ⟨u.comp (M.comp u'), fun δ => ?_⟩
    simp only [AddMonoidHom.comp_apply, hu, hM, map_add, map_nsmul]
  obtain ⟨w, hw, hs⟩ := pos G p _ A K hA hy'
  set ℓ := ((K + 1) ^ Fintype.card p + 1) ^ Fintype.card p with hℓ
  have hB1 : (1 : ℝ) ≤ B := by linarith
  have hB' : 2 ≤ B ^ (ℓ + 1) := hB.trans (le_self_pow₀ hB1 (Nat.succ_ne_zero _))
  have h1 := fun s : Finset (Fin K) => (hc₀ _ hB').2 ((fun j => u (y (w j))) '' s) (by
    rintro _ ⟨j, _, rfl⟩ a
    have := hb _ _ (hw j) a.1 a.2
    rwa [Int.norm_eq_abs] at this)
  choose Δ h0 hle hΔ using h1
  refine ⟨∏ s ∈ Finset.univ.powersetCard (Fintype.card p), Δ s, Finset.prod_pos fun s _ => h0 s, ?_, ?_⟩
  · rw [Nat.cast_prod]
    refine le_trans (b := ∏ _s ∈ (Finset.univ : Finset (Fin K)).powersetCard (Fintype.card p), (B ^ (ℓ + 1)) ^ c₀)
      (by gcongr with s; exact hle s) ?_
    rw [Finset.prod_const, ← pow_mul, ← pow_mul, ← mul_assoc]
    refine pow_le_pow_right₀ hB1 (le_trans (Nat.mul_le_mul_left _ ?_) (w611250 K _ c₀))
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_le_pow _ _
  intro l hl hN φ
  by_cases hF : ∀ γ, {j | w385141 l (φ (y (γ * w j)))}.ncard ≤ Fintype.card p
  · exact Or.inr ⟨w, fun γ => (hF γ).trans (Nat.le_add_left _ _)⟩
  left
  obtain ⟨γ, hγ⟩ := not_forall.1 hF
  rw [Set.ncard_eq_toFinset_card'] at hγ
  obtain ⟨s, hsub, hcard⟩ := Finset.exists_subset_card_eq (not_le.1 hγ).le
  obtain ⟨M, hM⟩ := hy γ
  intro δ a b
  let ψ : (p → ℤ) →+ ℤ := (AddMonoidHom.mk' (fun z : w662671 g ℤ => z a b) fun _ _ => rfl).comp
    (φ.comp ((AddMonoidHom.id _ + 4 • M).comp u'))
  have hψ : ∀ ε, ψ (u (y ε)) = φ (y (γ * ε)) a b := fun ε => by
    rw [hM]
    rfl
  have h2 := hΔ s (u (y (γ⁻¹ * δ))) (by rw [Set.image_image]; exact hs s hcard.ge _)
  have h3 : ∀ z ∈ Submodule.span ℤ ((fun j => u (y (w j))) '' s), (l : ℤ) ∣ ψ z := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j, hj, rfl⟩ := hz
      rw [hψ]
      exact (Set.mem_toFinset.1 (hsub hj)) a b
    | zero => simp
    | add _ _ _ _ h h' => rw [map_add]; exact dvd_add h h'
    | smul r _ _ h => rw [map_zsmul]; exact Dvd.dvd.mul_left h r
  have h4 := h3 _ h2
  rw [map_zsmul, hψ, mul_inv_cancel_left, smul_eq_mul] at h4
  refine ((Nat.prime_iff_prime_int.1 hl).dvd_or_dvd h4).resolve_left fun h => hN ?_
  exact (Int.natCast_dvd_natCast.1 h).trans
    (Finset.dvd_prod_of_mem _ (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hcard⟩))
end w810138.w527224
end

section
set_option linter.deprecated false
namespace w810138.w527224
open Matrix Complex Filter Topology Metric
open w810138.w468798 (w768082 w541248 sym w074208 w624951 w177209 w990159 w154094 w919917 v996760 w052118 w468274 w925139 v017302 w927159 v645707)
open MvPolynomial (eval)
variable {g : ℕ}
theorem w254881 : w700457 → w254092 := by
  intro w401430 g R₀ hR hg₀
  obtain ⟨hmul, w313712, -⟩ := w401430 g
  set N := Fintype.card (w613553 g × w613553 g) with hN
  refine ⟨Module.finrank ℝ (w662671 g ℝ) + 2 * (N + 2), (by
    have w277002 := fun j => w299695.Le.v570375 (j := j) (w299695.w718892 0 hg₀)
    refine w299695.up (w299695.v791119 (k := 0) hR ?_)
    rw [Module.finrank_matrix, Module.finrank_self, hN]
    repeat' first
      | with_reducible exact w277002 _
      | with_reducible apply w299695.Le.add
      | with_reducible apply w299695.Le.mul
      | with_reducible apply w299695.Le.pow
      | with_reducible apply w299695.Le.v576702
      | with_reducible apply w299695.Le.max
      | with_reducible apply w299695.w090616.v365686
      | with_reducible apply w299695.w090616.v508012
      | with_reducible apply w299695.w090616.add
      | with_reducible apply w299695.w090616.mul
      | with_reducible apply w299695.w090616.pow
      | with_reducible apply w299695.w090616.max
      | with_reducible apply w299695.Le.w525027
      | with_reducible apply w299695.Le.w109297
      | (apply w299695.Le.v458496; decide)
      | (apply w299695.w090616.v458496; norm_num; done)), fun G _ σ σ' A y B hB hy hA => ⟨?_, ?_⟩⟩
  · have hB1 : 1 ≤ B := by linarith
    have hNB : (N : ℝ) ≤ B ^ N :=
      (by exact_mod_cast Nat.lt_two_pow_self.le : (N : ℝ) ≤ 2 ^ N).trans (pow_le_pow_left₀ zero_le_two hB N)
    have h1 : w488775 1 (1 : w662671 g ℤ) := fun i j => by
      rw [one_apply]
      split_ifs <;> simp
    have word : ∀ τ : G →* w467740 g, (∀ a ∈ A, w488775 B (τ a).1 ∧ w488775 B (τ a)⁻¹.1) → ∀ k γ, v968609 A k γ →
        w488775 (B ^ ((N + 2) * k)) (w416691 (τ γ)) ∧ w488775 (B ^ ((N + 2) * k)) (w416691 (τ γ)⁻¹) := by
      rintro τ hτ k _ ⟨L, hL, w569935, rfl⟩
      suffices h : w488775 (B ^ ((N + 2) * L.length)) (w416691 (τ L.prod)) ∧ w488775 (B ^ ((N + 2) * L.length)) (w416691 (τ L.prod)⁻¹) by
        have := pow_le_pow_right₀ hB1 (Nat.mul_le_mul_left (N + 2) hL)
        exact ⟨w799569 h.1 this, w799569 h.2 this⟩
      clear hL
      induction L with
      | nil => simpa [w313712] using h1
      | cons δ L ih =>
        obtain ⟨h2, h3⟩ := ih fun x hx => w569935 x (List.mem_cons_of_mem _ hx)
        obtain ⟨h4, h5⟩ := hτ δ (w569935 δ List.mem_cons_self)
        have w911673 : N * (B ^ 2 * B ^ ((N + 2) * L.length)) ≤ B ^ ((N + 2) * (L.length + 1)) :=
          (mul_le_mul_of_nonneg_right hNB (by positivity)).trans_eq (by ring)
        rw [List.prod_cons, map_mul, _root_.mul_inv_rev, hmul, hmul, List.length_cons]
        exact ⟨w799569 (w228890 (w888080 h4 h5) h2) w911673,
          w799569 (w228890 h3 (w888080 h5 (by rwa [inv_inv]))) (by rwa [mul_comm _ (B ^ 2)])⟩
    intro k γ hγ
    obtain ⟨h2, h3⟩ := word σ (fun a ha => ⟨(hA a ha).1, (hA a ha).2.1⟩) k γ hγ
    obtain ⟨-, h4⟩ := word σ' (fun a ha => (hA a ha).2.2) k γ hγ
    rw [← pow_mul]
    have h5 : B ^ ((N + 2) * k) ≤ B ^ ((Module.finrank ℝ (w662671 g ℝ) + 2 * (N + 2)) * (k + 1)) :=
      pow_le_pow_right₀ hB1 (Nat.mul_le_mul (by omega) (by omega))
    refine ⟨w799569 (w228890 (w228890 h2 hy) h4) ?_, w799569 h2 h5, w799569 h3 h5⟩
    calc (N : ℝ) * (N * (B ^ ((N + 2) * k) * B) * B ^ ((N + 2) * k))
        ≤ B ^ N * (B ^ N * (B ^ ((N + 2) * k) * B) * B ^ ((N + 2) * k)) := by gcongr
      _ = B ^ (2 * (N + 2) * k + 2 * N + 1) := by ring
      _ ≤ _ := pow_le_pow_right₀ hB1 (by nlinarith [Nat.zero_le (Module.finrank ℝ (w662671 g ℝ) * (k + 1))])
  set o : G → w662671 g ℤ := fun γ => w416691 (σ γ) * y * w416691 (σ' γ)⁻¹ with ho
  have tmul : ∀ a b : w662671 g ℤ, w678029 (a * b) = w678029 a * w678029 b := fun a b => Matrix.map_mul (f := Int.castRingHom ℝ)
  let U : ℕ → Submodule ℝ (w662671 g ℝ) := fun k => Submodule.span ℝ (Set.range fun γ : {γ // v968609 A k γ} => w678029 (o γ))
  have w965897 : ∀ k m γ, k ≤ m → v968609 A k γ → v968609 A m γ := fun k m γ h ⟨L, h1, h2⟩ => ⟨L, h1.trans h, h2⟩
  obtain ⟨k, hk, hU⟩ := w829423 U fun k => Submodule.span_mono (by
    rintro _ ⟨γ, rfl⟩
    exact ⟨⟨γ.1, w965897 _ _ _ (Nat.le_succ k) γ.2⟩, rfl⟩)
  have w424931 : ∀ a γ, w678029 (o (a * γ)) = w678029 (w416691 (σ a)) * w678029 (o γ) * w678029 (w416691 (σ' a)⁻¹) := fun a γ => by
    simp only [ho, map_mul, _root_.mul_inv_rev, hmul, tmul, Matrix.mul_assoc]
  have w264725 : ∀ γ ∈ Submonoid.closure A, w678029 (o γ) ∈ U k := fun γ hγ => by
    induction hγ using Submonoid.closure_induction_left with
    | one => exact Submodule.subset_span ⟨⟨1, [], Nat.zero_le _, by simp, rfl⟩, rfl⟩
    | mul_left a ha γ _ ih =>
      rw [w424931]
      refine Submodule.span_le (p := (U k).comap ((LinearMap.mulRight ℝ (w678029 (w416691 (σ' a)⁻¹))).comp
        (LinearMap.mulLeft ℝ (w678029 (w416691 (σ a)))))) |>.2 ?_ ih
      rintro _ ⟨⟨_, L, h1, h2, rfl⟩, rfl⟩
      refine hU (Submodule.subset_span ⟨⟨a * L.prod, a :: L, by simpa using h1, ?_, List.prod_cons⟩, w424931 _ _⟩)
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      exacts [ha, h2 x hx]
  obtain ⟨κ, a, -, w217862, hli⟩ := exists_linearIndependent' ℝ fun γ : {γ // v968609 A k γ} => w678029 (o γ)
  have : Finite κ := hli.finite
  have : Fintype κ := Fintype.ofFinite κ
  have hc := hli.fintype_card_le_finrank
  let e := (Fintype.equivFin κ).symm
  refine ⟨_, fun i => (a (e i)).1, by omega, fun i => w965897 _ _ _ (by omega) (a (e i)).2, hli.comp e e.injective,
    fun γ hγ => ?_⟩
  refine Submodule.span_mono ?_ (w217862.symm.le (w264725 γ hγ))
  rintro _ ⟨i, rfl⟩
  obtain ⟨i, rfl⟩ := e.surjective i
  exact ⟨_, ⟨i, rfl⟩, rfl⟩
end w810138.w527224
end

section
namespace w810138.w527224.G
open Matrix Complex Filter Topology Metric
open w810138.w468798 (w768082 w541248 sym w074208 w624951 w177209 w990159 w154094 w919917 v996760 w052118 w468274 w925139 v017302 w927159 v645707)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem w582006 : v804937 → w556393 → w129794 → w311857 → w700457 → w375361 → w797926 := fun l1 _ w285968 w924829 _ t2 g R₀ hR hg₀ => by
  obtain ⟨-, -, t2⟩ := t2 g
  refine ⟨Fintype.card (w613553 g × w613553 g) + 1, (by
    have w277002 := fun j => w299695.Le.v570375 (j := j) (w299695.w718892 0 hg₀)
    refine w299695.w956890 (w299695.w117147 (k := 0) hR ?_)
    repeat' first
      | with_reducible exact w277002 _
      | with_reducible apply w299695.Le.add
      | with_reducible apply w299695.Le.mul
      | with_reducible apply w299695.Le.pow
      | with_reducible apply w299695.Le.v576702
      | with_reducible apply w299695.Le.max
      | with_reducible apply w299695.w090616.v365686
      | with_reducible apply w299695.w090616.v508012
      | with_reducible apply w299695.w090616.add
      | with_reducible apply w299695.w090616.mul
      | with_reducible apply w299695.w090616.pow
      | with_reducible apply w299695.w090616.max
      | with_reducible apply w299695.Le.w525027
      | with_reducible apply w299695.Le.w109297
      | (apply w299695.Le.v458496; decide)
      | (apply w299695.w090616.v458496; norm_num; done)), le_add_of_nonneg_left (Nat.cast_nonneg _), fun 𝔩 τ N v hn hp => ?_⟩
  obtain ⟨H, hH, w087246, w105579, w358612⟩ := t2 τ hn.1
  obtain ⟨a1, -, -, -, -, w142267⟩ := w924829 g 𝔩 τ hn
  obtain ⟨w747348, w583709, w462446, w810668⟩ := w142267 N v hp
  change ∀ Y, v987712 (w678029 v) Y ∈ _ at w747348
  change ∀ Y ∈ _, v987712 (w678029 v) Y = _ at w583709
  change ∀ Y Z, (v987712 (w678029 v) Y * Z).trace = (Y * v987712 (w678029 v) Z).trace at w462446
  change ∀ Y, v987712 (w678029 v) _ = _ * v987712 (w678029 v) Y - v987712 (w678029 v) Y * _ at w810668
  change ∀ A B, w427383 A ⬝ᵥ H *ᵥ w427383 B = _ at w358612
  have hN : (0 : ℝ) < N := by exact_mod_cast hp.1
  have w573381 : w678029 v * w678029 v = (N : ℝ) • w678029 v := w243295 fun Y => by rw [w889865, v501751, w583709 _ (w747348 Y)]
  have w513829 := J_squared (Fin g) ℝ
  have k : ∀ Y ∈ w398963 𝔩, ∀ B, w427383 Y ⬝ᵥ H *ᵥ w427383 B = (w040329 τ * Y * w040329 τ * B).trace := fun Y hY B => by
    have s : Yᵀ * J (Fin g) ℝ = -(J (Fin g) ℝ * Y) := eq_neg_of_add_eq_zero_left (w275349 w285968 hn.2.1 hY)
    have e : J (Fin g) ℝ * (-(J (Fin g) ℝ * Y) * w040329 τ * B * w040329 τ) = Y * w040329 τ * B * w040329 τ := by
      linear_combination (norm := noncomm_ring) -(w513829 * Y * w040329 τ * B * w040329 τ)
    rw [w358612, s, trace_mul_comm, e, trace_mul_comm]
    simp only [mul_assoc]
  have s1 : (w678029 v)ᵀ * H * w678029 v = (N : ℝ) • ((w678029 v)ᵀ * H) := by
    refine Matrix.ext_iff_mulVec.2 fun y => dotProduct_eq _ _ fun x => ?_
    have e1 := k _ (w747348 (v482476 x)) (v482476 y)
    have e2 := k _ (w747348 (v482476 x)) (v987712 (w678029 v) (v482476 y))
    rw [← w462446, w583709 _ (a1 _ (w747348 (v482476 x))), smul_mul_assoc, trace_smul, ← e1] at e2
    change (w678029 v *ᵥ x) ⬝ᵥ H *ᵥ (w678029 v *ᵥ y) = _ • ((w678029 v *ᵥ x) ⬝ᵥ H *ᵥ y) at e2
    rw [smul_mulVec, smul_dotProduct]
    simp only [← mulVec_mulVec, mulVec_transpose, ← dotProduct_mulVec]
    rw [dotProduct_comm, e2, dotProduct_comm]
  have hs : (w678029 v)ᵀ * H = H * w678029 v := by
    have := congrArg transpose s1
    simp only [transpose_mul, transpose_smul, transpose_transpose, w777029 hH.posSemidef, ← mul_assoc] at this
    exact smul_right_injective _ hN.ne' (s1.symm.trans this)
  obtain ⟨f1, f2⟩ := w402807 hH hN hs w573381
  refine ⟨w243295 fun Y => ?_, fun y => ?_, fun B hB h => ?_, fun x hx => ((w285968 g).2.2.1 𝔩 x).2 fun A hA => ?_,
    fun α w431854 hc => ⟨hp.1, fun A => ?_⟩⟩
  · simp only [w775884, w227500, w889865, w868788, w471671, w810668, sub_self]
  · rw [w087246, w087246]
    have : 0 ≤ (y * H⁻¹ * yᵀ * H).trace := by
      by_cases h0 : y = 0
      · simp [h0]
      · exact (w379283 hH.inv hH h0).le
    nlinarith [f1 y, mul_nonneg (sq_nonneg (N : ℝ)) this]
  · refine w006661 (w001993.1 (f2 _ (w105579 B h).1 (w105579 B h).2)) ?_
    have : 0 ≤ N * B ^ 4 := by positivity
    nlinarith
  · have e := congrArg (fun z => v987712 z (toR A)) hx
    simp only [w775884, w227500, w889865, w868788, w471671, w583709 _ (w646576 hA), mul_smul_comm, smul_mul_assoc,
      ← smul_sub, sub_eq_zero] at e
    exact ((w398963 𝔩).smul_mem_iff hN.ne').1 (e ▸ w747348 _)
  · obtain ⟨c1, c2⟩ := hp.2 (v987712 (w416691 α⁻¹) A)
    have e : ∀ (β : w467740 g) X, v886128 (v987712 (w416691 β) X) = w919917 ℚ β (v886128 X) := fun β X => by
      rw [w923733, w231131, w231131]; rfl
    rw [w889865, w889865, e]
    refine ⟨(w998303 hc _).1 c1, fun Y hY => ?_⟩
    have := c2 (w919917 ℚ α⁻¹ Y) ((w998303 hc _).2 (by rwa [w571660]))
    rw [← w734718 α, w501556, w560700, w571660, e] at this
    rw [← this]
    congr 3
    conv_lhs => rw [← w571660 α (v886128 A)]
    simp only [w919917, mul_smul_comm, smul_mul_assoc]
end w810138.w527224.G
end

section
namespace w810138.w527224.G
open Matrix Complex Filter Topology Metric
open w810138.w468798 (w768082 w541248 sym w074208 w624951 w177209 w990159 w154094 w919917 v996760 w052118 w468274 w925139 v017302 w927159 v645707)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem w508550 : w837757 → w375361 → w422326 → w356060 := fun w602365 t2 w823203 g R₀ hR hg₀ => by
  obtain ⟨-, -, t2⟩ := t2 g
  obtain ⟨_, -, w823203⟩ := w823203 g
  set P : ℕ := Fintype.card (w613553 g × w613553 g) with hP
  obtain ⟨c, e₁, hc⟩ := w299695.w021302 ((P * P : ℕ) * 4 * ((P * P).factorial * ((P : ℝ) ^ 4 + 1) ^ (P * P))) (2 + 2 * (P * P))
  refine ⟨c, (by
    have w277002 := fun j => w299695.Le.v570375 (j := j) (w299695.w718892 0 hg₀)
    refine w299695.up (w299695.v791119 (k := 0) hR ?_)
    rw [e₁, hP]
    repeat' first
      | with_reducible exact w277002 _
      | with_reducible apply w299695.Le.add
      | with_reducible apply w299695.Le.mul
      | with_reducible apply w299695.Le.pow
      | with_reducible apply w299695.Le.v576702
      | with_reducible apply w299695.Le.max
      | with_reducible apply w299695.w090616.v365686
      | with_reducible apply w299695.w090616.v508012
      | with_reducible apply w299695.w090616.add
      | with_reducible apply w299695.w090616.mul
      | with_reducible apply w299695.w090616.pow
      | with_reducible apply w299695.w090616.max
      | with_reducible apply w299695.Le.w525027
      | with_reducible apply w299695.Le.w109297
      | (apply w299695.Le.v458496; decide)
      | (apply w299695.w090616.v458496; norm_num; done)), fun 𝔩 τ N v n x B hn hp hB hN hx li st => ?_⟩
  obtain ⟨H, hH, w087246, -⟩ := t2 τ hn.1
  obtain ⟨d0, d1, -⟩ := w823203 𝔩 τ N v hn hp
  let φ : Module.End ℝ (w662671 g ℝ) := LinearMap.mulRight ℝ (w678029 v) - LinearMap.mulLeft ℝ (w678029 v)
  have hφ : ∀ y, φ y = y * w678029 v - w678029 v * y := fun _ => rfl
  have hφ' : ∀ y, φ (w678029 y) = w678029 (y * v - v * y) := fun y => by rw [w902903, w064635, w064635, hφ]
  have cm : Commute (w387423 (w040329 τ) (w040329 τ)) φ := by
    ext1 y
    rw [w775884] at d0
    simp only [Module.End.mul_apply, w775884, hφ]
    linear_combination (norm := noncomm_ring) y * d0 - d0 * y
  have hs : w869456 (Set.range x) = Submodule.span ℝ (Set.range fun i => w678029 (x i)) := by
    rw [w869456, ← Set.range_comp]; rfl
  let w985113 : Matrix (Fin n) (Fin n) ℤ := of fun i j => w067630 (x i) (x j)
  let w195340 : Matrix (Fin n) (Fin n) ℤ := of fun i j => w067630 (x i * v - v * x i) (x j * v - v * x j)
  have := w602365 _ (w283160 (w930260 g ℝ) (w930260 g ℝ)) (w179415 (w040329 τ)) φ n (fun i => w678029 (x i)) (4 * N ^ 2)
    ((Int.castRingHom ℝ).mapMatrix w985113) ((Int.castRingHom ℝ).mapMatrix w195340)
    (fun u w => (w087246 u w).trans ((w811561 (w777029 hH.inv.posSemidef) (w777029 hH.posSemidef) _ _).trans (w087246 w u).symm))
    (fun u hu => (w379283 hH.inv hH hu).trans_eq (w087246 u u).symm)
    ((Commute.one_left φ).add_left (((cm.pow_left 2).mul_left
      ((cm.pow_left 2).add_left (Commute.ofNat_left 16 φ))).smul_left _)) d1 li
    (fun i => by
      have m := w696644 (Set.mem_range_self (f := x) i)
      rw [← hs]
      simp only [w179415, LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply, pow_two,
        Module.End.ofNat_apply, Module.End.one_apply]
      exact add_mem m (Submodule.smul_mem _ _ (st _ (st _ (add_mem (st _ (st _ m)) (nsmul_mem m _))))))
    (fun i j => ⟨w429367 _ _, by rw [hφ', hφ']; exact w429367 _ _⟩)
  rcases this with h | ⟨h1, h2⟩
  · refine Or.inl fun y hy => sub_eq_zero.1 ?_
    exact w237358 φ ⊥ (by rintro _ ⟨i, rfl⟩; exact h i) y hy
  have e : (((Int.castRingHom ℝ).mapMatrix w985113).adjugate * (Int.castRingHom ℝ).mapMatrix w195340).trace =
      ((w985113.adjugate * w195340).trace : ℤ) := by
    rw [← RingHom.map_adjugate, ← map_mul]; simp [trace]
  rw [e] at h1 h2
  refine Or.inr ⟨(w985113.adjugate * w195340).trace.natAbs, Int.natAbs_pos.2 (by exact_mod_cast h1), ?_, fun l hl => ?_⟩
  · rw [Nat.cast_natAbs, Int.cast_abs]
    refine h2.trans (le_trans ?_ (hc B hB))
    have hn' : n ≤ P * P := by
      have := li.fintype_card_le_finrank
      rwa [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin] at this
    have hG : ∀ i j, |(Int.castRingHom ℝ).mapMatrix w985113 i j| ≤ ((P : ℝ) ^ 4 + 1) * B ^ 2 := fun i j => by
      have := w953059 (w267958 (w267958 (w267958 (w001993.2 (hx i)) w052647) (w292773 (w001993.2 (hx j)))) w052647)
      refine ((congrArg abs (w429367 (x i) (x j))).trans_le this).trans ?_
      rw [← hP]; nlinarith [sq_nonneg B]
    have hd := Matrix.det_le (abv := AbsoluteValue.abs) hG
    rw [Fintype.card_fin, nsmul_eq_mul, AbsoluteValue.abs_apply] at hd
    have o : 1 ≤ ((P : ℝ) ^ 4 + 1) * B ^ 2 := by
      have : (0 : ℝ) ≤ (P : ℝ) ^ 4 := by positivity
      nlinarith [mul_nonneg this (sq_nonneg B)]
    calc _ ≤ ((P * P : ℕ) : ℝ) * (4 * B ^ 2) * ((P * P).factorial * (((P : ℝ) ^ 4 + 1) * B ^ 2) ^ (P * P)) := by
          gcongr
          refine hd.trans ?_
          gcongr
      _ = _ := by rw [mul_pow, ← pow_mul, pow_add]; ring
  · refine Int.natCast_dvd.1 (Finset.dvd_sum fun i _ => w899084 _ (fun i j => ?_) i i)
    exact Finset.dvd_sum fun p _ => w307545 (w307545 (w307545 (hl i) _) _) _ p p
end w810138.w527224.G
end

section
namespace w810138.w527224.G
open Matrix Complex Filter Topology Metric
open w810138.w468798 (w768082 w541248 sym w074208 w624951 w177209 w990159 w154094 w919917 v996760 w052118 w468274 w925139 v017302 w927159 v645707)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem w094834 (w395834 : w254092) (cg : w356060) (g R₀ : ℕ) (hR : w299695.w524132 R₀) (hg₀ : g ≤ R₀) : ∃ c : ℕ, c ≤ w299695.E 4 R₀ ∧
    ∀ (G : Type) [Group G] (σ σ' : G →* w467740 g) (A : Set G)
    (y : w662671 g ℤ) (B : ℝ) (𝔥 : Lie g) τ N v, 2 ≤ B → w488775 B y → w681938 σ A B → w681938 σ' A B → w496948 𝔥 τ → v547096 𝔥 N v →
    (N : ℝ) ≤ B → Stab (w387423 (w040329 τ) (w040329 τ)) (w328107 σ σ' A y) → (∀ z ∈ w869456 (w328107 σ σ' A y), z * w678029 v = w678029 v * z) ∨
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ l, (∀ z ∈ w328107 σ σ' A y, w385141 l (z * v - v * z)) → l ∣ m := by
  obtain ⟨c₁, b₁, w395834⟩ := w395834 g R₀ hR hg₀
  obtain ⟨c₂, b₂, cg⟩ := cg g R₀ hR hg₀
  refine ⟨(c₁ * (c₁ + 1) + 1) * c₂, (by
    have w277002 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 3) b₁)
    have w747348 := fun j => w299695.Le.v570375 (j := j) (w299695.up (k := 3) b₂)
    refine w299695.up (w299695.v791119 (k := 3) hR ?_)
    repeat' first
      | with_reducible exact w277002 _
      | with_reducible exact w747348 _
      | with_reducible apply w299695.Le.add
      | with_reducible apply w299695.Le.mul
      | with_reducible apply w299695.Le.pow
      | with_reducible apply w299695.Le.v576702
      | with_reducible apply w299695.Le.max
      | with_reducible apply w299695.w090616.v365686
      | with_reducible apply w299695.w090616.v508012
      | with_reducible apply w299695.w090616.add
      | with_reducible apply w299695.w090616.mul
      | with_reducible apply w299695.w090616.pow
      | with_reducible apply w299695.w090616.max
      | with_reducible apply w299695.Le.w525027
      | with_reducible apply w299695.Le.w109297
      | (apply w299695.Le.v458496; decide)
      | (apply w299695.w090616.v458496; norm_num; done)), fun G _ σ σ' A y B 𝔥 τ N v hB hy s s' hn hp hN st => ?_⟩
  obtain ⟨b, n, w, -, hw, li, sp⟩ := w395834 G σ σ' A y B hB hy fun a ha => ⟨(s a ha).1, (s a ha).2, s' a ha⟩
  have sub : (Set.range fun i => w416691 (σ (w i)) * y * w416691 (σ' (w i))⁻¹) ⊆ w328107 σ σ' A y := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨L, -, h1, h2⟩ := hw i
    exact ⟨w i, h2 ▸ list_prod_mem fun a ha => Submonoid.subset_closure (h1 a ha), rfl⟩
  have e : w869456 (Set.range fun i => w416691 (σ (w i)) * y * w416691 (σ' (w i))⁻¹) = w869456 (w328107 σ σ' A y) :=
    le_antisymm (Submodule.span_mono (Set.image_mono sub))
      (w237358 LinearMap.id _ (by rintro _ ⟨γ, h, rfl⟩; exact sp γ h))
  have := cg 𝔥 τ N v n _ (B ^ (c₁ * (c₁ + 1) + 1)) hn hp (hB.trans (w962675 hB _)) (hN.trans (w962675 hB _))
    (fun i => w006661 (b c₁ _ (hw i)).1 (by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by omega))) li
    (by unfold Stab; rwa [e])
  rw [e, ← pow_mul] at this
  exact this.imp_right fun ⟨m, h1, h2, h3⟩ => ⟨m, h1, h2, fun l hl => h3 l fun i => hl _ (sub ⟨i, rfl⟩)⟩
theorem w618588 : v804937 → w700457 → w254092 → w422326 → w356060 → w890922 := fun l1 _ w395834 w823203 cg g R₀ hR hg₀ => by
  obtain ⟨c, b₁, rr⟩ := w094834 w395834 cg g R₀ hR hg₀
  obtain ⟨_, -, w823203⟩ := w823203 g
  refine ⟨c, b₁, fun G _ ρ 𝒯 A B T 𝔥 N v F gen hB sh hT h1 h2 h3 s hs hn hp hN => ?_⟩
  have top : ∀ γ, γ ∈ Submonoid.closure A := fun γ => gen ▸ Submonoid.mem_top γ
  set Λ := w328107 (ρ false) (ρ false) A (w411305 ((ρ false T).1 - 1))
  have hU : ∀ γ, ∀ x ∈ (w869456 Λ).comap (w447472 ℝ), w919917 ℝ (ρ false γ) x ∈ (w869456 Λ).comap (w447472 ℝ) := fun γ x hx => by
    change w411305 (_ : v460876 g ℝ) ∈ w869456 Λ
    rw [w708840]; exact w869499 (w469956 (top γ)) _ hx
  refine (rr G _ _ A _ B 𝔥 _ N v hB hT sh sh hn hp hN (w237358 _ _ fun z hz => ?_)).imp
    (fun h => ⟨_, w196299 h3, fun γ => ?_, fun e => h1 ?_⟩) fun ⟨m, m1, w066881, w894543⟩ => ⟨m, m1, w066881, fun l hl => w894543 l ?_⟩
  · obtain ⟨Z, w617143, w020316⟩ := F.split false
    have m := w696644 hz
    obtain ⟨γ, -, rfl⟩ := hz
    simp only [w696869, w940235, v367423] at m ⊢
    have := w020316 _ hU s hs _ m
    have e := w617143 (γ * T * γ⁻¹)
    have e' := w428556 (R := ℝ) (ρ false (γ * T * γ⁻¹))
    rw [w775884, ← w184190]
    change w411305 (_ : v460876 g ℝ) ∈ w869456 Λ at this
    convert this using 2
    unfold w919917 at e
    generalize w154094 ℝ (ρ false (γ * T * γ⁻¹))⁻¹ = b at *
    generalize w154094 ℝ (ρ false (γ * T * γ⁻¹)) = a at *
    linear_combination (norm := noncomm_ring) a * Z * e' - e * a
  · refine (w823203 𝔥 _ N v hn hp).2.2.2.1 _ (sub_eq_zero.2 (h _ (hU γ _ ?_)))
    change w411305 (_ : v460876 g ℝ) ∈ w869456 Λ
    rw [← w940235]; exact w696644 w585817
  · have a3 := ((l1 g).1 _ hn.1).2.2.1
    have k := w196299 h3
    have h2' := congrArg (Int.castRingHom ℝ).mapMatrix h2
    rw [map_mul, map_zero] at h2'
    have h0 : ((ρ false T).1 - 1).map (Int.cast : ℤ → ℝ) = 0 := by
      change Matrix.map _ (Int.cast : ℤ → ℝ) * Matrix.map _ (Int.cast : ℤ → ℝ) = 0 at h2'
      generalize ((ρ false T).1 - 1).map (Int.cast : ℤ → ℝ) = x at *
      by_contra h0
      have := w379283 a3 PosDef.one (y := xᵀ) (by rwa [Ne, transpose_eq_zero])
      have z : xᵀ * w814766 (s false) * xᵀᵀ * 1 = 0 := by
        unfold w238469 at k
        rw [transpose_transpose, w814766]
        linear_combination (norm := noncomm_ring) J (Fin g) ℝ * e * x + J (Fin g) ℝ * w040329 (s false) * h2'
          - k * w040329 (s false) * x
      rw [z] at this; simp at this
    refine Subtype.ext (sub_eq_zero.1 ?_)
    ext i j
    exact Int.cast_eq_zero.1 (congrFun (congrFun h0 i) j)
  · rintro _ ⟨γ, -, rfl⟩
    simpa only [w696869] using hl γ
theorem w530163 : v804937 → w700457 → w254092 → w422326 → w356060 → w678232 → w106253 := fun l1 _ w395834 w823203 cg w249014 g R₀ hR hg₀ => by
  obtain ⟨c, b₁, rr⟩ := w094834 w395834 cg g R₀ hR hg₀
  obtain ⟨_, -, w823203⟩ := w823203 g
  refine ⟨c, b₁, fun G _ ρ 𝒯 A B b 𝔥 N v F gen hB sh hb s hs hn hp hN ne => ?_⟩
  have st := w772630 (ρ := ρ) gen
  have w582664 : Stab (w387423 (w040329 b) (w040329 b)) (w860844 ρ A) := w237358 _ _ (w190999
    (by rw [w957317, w775884, mul_one, one_mul, sub_self]; exact zero_mem _)
    fun j a y hy ih => ((w249014 g).2 G ρ 𝒯 F).2 false j _ (st j) _ hb y hy ih a)
  have w833695 : Stab (w387423 (w040329 (s false)) (w040329 (s false))) (w860844 ρ A) := fun y hy => by
    have := add_mem (F.key false false _ (st false) s hs _ hb y hy) (w582664 y hy)
    rwa [w769228, LinearMap.sub_apply, sub_add_cancel] at this
  have s1 : w681938 (MonoidHom.fst (w467740 g) (w467740 g)) (w917188 ρ A) B := by
    rintro _ ⟨j, a, ha, rfl⟩; simpa only [MonoidHom.coe_fst] using sh j a ha
  have s2 : w681938 (MonoidHom.snd (w467740 g) (w467740 g)) (w917188 ρ A) B := by
    rintro _ ⟨j, a, ha, rfl⟩; simpa only [MonoidHom.coe_snd] using sh false a ha
  refine (rr _ _ _ _ 1 B 𝔥 _ N v hB (w006661 w136660 (by linarith)) s1 s2 hn hp hN w833695).imp
    (fun h => ⟨w040329 (s true) - w040329 (s false), w253527 ((l1 g).1 _ (F.mem s hs _)).2.1 ((l1 g).1 _ hn.1).2.1,
      fun γ => ?_, fun e => ne (w318737 l1 (F.mem s hs _) hn.1 ?_)⟩)
    fun ⟨m, m1, w066881, w894543⟩ => ⟨m, m1, w066881, fun l v' hl => w894543 l (w681738 hl)⟩
  · refine (w823203 𝔥 _ N v hn hp).2.2.2.1 _ (sub_eq_zero.2 (h _ ?_))
    rw [w708840]
    refine w869499 (st false γ) _ ?_
    have := F.key false true _ (st true) s hs _ hb _ (w696644 w585817)
    rwa [w957317, w775884, mul_one, one_mul, ← w670152, sub_sub_sub_cancel_right] at this
  · linear_combination (norm := noncomm_ring) e
end w810138.w527224.G
end

section
namespace w810138.w527224.G
open Matrix Complex Filter Topology Metric
open w810138.w468798 (w768082 w541248 sym w074208 w624951 w177209 w990159 w154094 w919917 v996760 w052118 w468274 w925139 v017302 w927159 v645707)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
theorem w088327 (l1 : v804937) (w079641 : v972529) (w166225 : w556393) (w285968 : w129794) (w497427 : w973823) (w485162 : w814132) (w811016 : w753698) (w599009 : w997614) (w001567 : w383857) :
    w756968 := fun g R₀ hR hg₀ => by
  obtain ⟨c, b₁, w001567⟩ := w001567 g R₀ hR hg₀
  refine ⟨c, w299695.up b₁, fun G _ ρ 𝒯 𝔥 w643958 N F s hs τ hτ ha ⟨x, x1, w838305, w862646⟩ ha' hd hn => ?_⟩
  obtain ⟨𝔫, mem, w831843⟩ := v537254 l1 w079641 w166225 w285968 w599009 F 𝔥.normalizer hs (w627527 𝔥.le_normalizer ha.1.2.2)
  obtain ⟨𝔨, w456038, w475049, w303567, w824431⟩ := (w485162 g 𝔫 _).1 (w831843 s hs)
  have pf := ((w485162 g 𝔨 _).2 w475049).2.1
  have w513829 := ((l1 g).1 _ hn.1).1
  have w464246 : ∀ Y, Y ∈ v034485 (s false) ↔ w040329 (s false) * Y + Y * w040329 (s false) = 0 := fun Y => Iff.rfl
  have m1 : 𝔨 ≤ v804134 (s false) := w475049.2 _ fun Y ⟨w223984, y2⟩ => by
    have w501625 := ((mem Y).1 (w627527 w456038 w223984)).2 1
    rw [map_one, w903492] at w501625
    have w822701 := w480038 (((w285968 g).2.2.1 𝔥 Y).1 w501625) _ ha.1.2.2
    have w372155 := w480038 (x := w040329 (s false)) (U := w398963 (v804134 (s false))) (fun A hA => by
      have := w480038 (x := toR A) (U := w398963 (v804134 (s false))) (fun B hB => by
        have := w646576 (ha.2 A hA B hB)
        rwa [w461544, w229953, w229953] at this) _ ha.1.2.2
      simpa only [neg_sub] using neg_mem this) _ w822701
    have w556408 := (w464246 Y).1 y2
    refine ((w398963 (v804134 (s false))).smul_mem_iff (show ((4 : ℕ) : ℝ) ≠ 0 by norm_num)).1 ?_
    rw [Nat.cast_smul_eq_nsmul]
    convert w372155 using 1
    linear_combination (norm := noncomm_ring) w513829 * Y + 3 * Y * w513829 - 2 * w556408 * w040329 (s false)
  obtain ⟨-, -, d1, d2, -⟩ := (w811016 g _).2.1 w643958 ha'.1
  have w066881 : 𝔨 ≤ w643958 := m1.trans (((w285968 g).2.2.2.2 _ hn.1).2 _ ((d2 _).1 ((d1 _).2 hn)).2.2)
  have w894543 : v804134 (τ false) ≤ 𝔫.normalizer :=
    ((w285968 g).2.2.2.2 _ ha'.1.1).2 _ (((w285968 g).2.2.1 𝔫 _).2 (w831843 τ hτ).2.2)
  obtain ⟨N', n1, w570428⟩ := w001567 w643958 𝔨 _ N hn w475049.1 w066881 (fun y hy => (LieSubalgebra.mem_normalizer_iff _ _).2
    (v511422 pf (fun a h => w824431 (v511422 pf (fun a h => w894543 (ha'.2 y hy a (w066881 h))) w456038 a h)) le_rfl)) pf hd
  refine ⟨𝔨, N', fun h0 => w862646 ?_, w475049, m1, w570428, by exact_mod_cast n1⟩
  have := (((w497427 g 𝔫 _ (w831843 s hs)).2.2.2.1 𝔨 w475049.1).1.1 w303567.symm.subset)
    ⟨w480038 (w831843 s hs).2.2 x ((mem x).2 ⟨x1, w838305⟩), (w464246 _).2 (by linear_combination (norm := noncomm_ring) w513829 * x - x * w513829)⟩
  have z := w134771 (𝔩 := 𝔨) LinearMap.id ⊥ (fun A hA => by
    rw [h0, LieSubalgebra.mem_bot] at hA
    rw [hA, Submodule.mem_bot]; ext; simp [toR]) _ this
  exact (sub_eq_zero.1 z).symm
end w810138.w527224.G
end
