import P.M51173
import P.M90901

section

noncomputable section
namespace w439130.V.v817492
open w357961 w357961.w560388.w846893 MvPolynomial w439130.V.w618655 w439130.V.v621234
  w439130.V.v817492.w339330
open w439130.w966260.Core (v827334)
open w357961.w080701 (w702044)

private theorem w913250 {p : ℕ} [Fact p.Prime] {γ : Type} {s n : ℕ} (hn : 0 < n)
    (c₀ : γ → w702044 p)
    (f : MvPolynomial (γ ⊕ Fin s) ℤ) :
    w021680 (fun g => (C (c₀ g) : v129527 (w702044 p) fun _ : Fin s => n)) (fun l => X ⟨(l, 0), hn⟩) f ∈
      w271546 p _ (w702044 p) 1 (f.totalDegree * ((p : ℝ) / p ^ n)) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hq : (0 : ℝ) ≤ (p : ℝ) / p ^ n := (div_pos hp (pow_pos hp n)).le
  refine w483446
    (fun e : ℕ => {Q | Q ∈ w271546 p (fun _ : Fin s => n) (w702044 p) 1 (e * ((p : ℝ) / p ^ n))})
    (fun a b hab Q hQ => w606670.2 fun d hd => (w606670.1 hQ d hd).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hab) hq)) (fun m => ?_)
    (fun e Q Q' hQ hQ' =>
      Submodule.add_mem (w271546 p (fun _ : Fin s => n) (w702044 p) 1 (e * ((p : ℝ) / p ^ n))) hQ hQ')
    (fun e e' Q Q' hQ hQ' => ?_) _ (fun i => ?_) f
  · change (m : v129527 (w702044 p) fun _ : Fin s => n) ∈ w271546 p _ (w702044 p) 1 (((0 : ℕ) : ℝ) * ((p : ℝ) / p ^ n))
    rw [Nat.cast_zero, zero_mul, ← map_intCast (C : w702044 p →+* v129527 (w702044 p) fun _ : Fin s => n) m]
    exact w879107 _ le_rfl
  · have h := w294710 hQ hQ'
    change Q * Q' ∈ w271546 p _ (w702044 p) 1 (((e + e' : ℕ) : ℝ) * ((p : ℝ) / p ^ n))
    rwa [Nat.cast_add, add_mul]
  · cases i with
    | inl g => exact w879107 _ (by positivity)
    | inr l =>
      change (X ⟨(l, 0), hn⟩ : v129527 (w702044 p) fun _ : Fin s => n) ∈ w271546 p _ (w702044 p) 1
          (((1 : ℕ) : ℝ) * ((p : ℝ) / p ^ n))
      have h := v748001.w825008 p (w702044 p) n (η := Fin s) ⟨(l, 0), hn⟩
      simpa [w269440] using h

private theorem w758356 {a : ℕ} {G : ℕ → ℕ} (hG : w976274 a G) (b : ℕ) : (b + 1) ^ 5 ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold w522146
  calc (b + 1) ^ 5 ≤ (a + b + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 :=
      Nat.pow_le_pow_right (by omega) ((by norm_num : 5 ≤ 10 ^ 2).trans
          (Nat.pow_le_pow_left (by omega) 2))

private theorem w016201 {G : ℕ → ℕ} (hG : ∀ b, b ≤ G b) (k b : ℕ) : b ≤ G^[k] b := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (hG _)

private theorem w205495 {a : ℕ} {G G' : ℕ → ℕ} (hS : v155653 a G G') (g c₁ c₂ : ℕ)
    (h₁ : c₁ ≤ G (g + (2 * g + 1))) (h₂ : c₂ ≤ G (1 + g)) :
    (g + 1) * ((g + 1) * ((c₂ + (g + g * c₁)) * g)) ≤ G' g := by
  have hf := w758356 hS.1
  have hmono := hS.1.1
  have w759487 : ∀ b, b ≤ G b := by
    intro b
    have w147580 : (b + 1) ^ 1 ≤ (b + 1) ^ 5 := Nat.pow_le_pow_right (Nat.succ_pos b) (by norm_num)
    have := hf b
    rw [pow_one] at w147580
    omega
  set X := G (g + (2 * g + 1)) with hX
  have w711106 : g ≤ X := le_trans (by omega) (w759487 (g + (2 * g + 1)))
  have w057751 : c₂ ≤ X := h₂.trans (hmono (by omega))
  have w724196 : (g + 1) * ((g + 1) * ((c₂ + (g + g * c₁)) * g)) ≤ (X + 1) ^ 5 := by
    have e : (X + 1) ^ 3 = (X + (X + X * X)) * X + (X * X + 3 * X + 1) := by ring
    calc (g + 1) * ((g + 1) * ((c₂ + (g + g * c₁)) * g))
        ≤ (X + 1) * ((X + 1) * ((X + (X + X * X)) * X)) := by gcongr
      _ ≤ (X + 1) * ((X + 1) * (X + 1) ^ 3) := by rw [e]; gcongr; exact Nat.le_add_right _ _
      _ = (X + 1) ^ 5 := by ring
  have h3 : g + (2 * g + 1) ≤ G g := by
    have w429335 : (g + 1) ^ 2 ≤ (g + 1) ^ 5 := Nat.pow_le_pow_right (Nat.succ_pos g) (by norm_num)
    have : g + (2 * g + 1) ≤ (g + 1) ^ 2 := by
      have e : (g + 1) ^ 2 = g * g + 2 * g + 1 := by ring
      have := Nat.le_mul_self g
      omega
    exact this.trans (w429335.trans (hf g))
  calc (g + 1) * ((g + 1) * ((c₂ + (g + g * c₁)) * g)) ≤ G X := w724196.trans (hf X)
    _ ≤ G (G (G g)) := hmono (hmono h3)
    _ = G^[3] g := rfl
    _ ≤ G^[6] (G^[3] g) := w016201 w759487 6 _
    _ = G^[9] g := (Function.iterate_add_apply G 6 3 g).symm
    _ ≤ G' g := hS.2 g

theorem w663700 : w339330 := by
  intro a G G' hS hR γ Φ _ _ s 𝓜 I n g hV hn hna
  obtain ⟨hM, w833363, hB⟩ := hV
  have hg1 : 1 ≤ g := by
    have := hB.1
    simp only [Fintype.card_unit] at this
    omega
  have w602629 := hB.2.1
  have w739831 := hB.2.2.1
  have w619103 := hB.2.2.2.1
  obtain ⟨c₁, hc₁, hR₁⟩ := hR g (2 * g + 1) n hna
  obtain ⟨c₂, hc₂, hR₂⟩ := hR 1 g n hna
  have hbound := w205495 hS g c₁ c₂ hc₁ hc₂
  refine ⟨(c₂ + (g + g * c₁)) * g, le_trans ?_ hbound, fun p _ c hc P hP => ?_⟩
  · exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos g)).trans
      (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos g)))
  classical
  obtain ⟨a₀, w519931, b₀, e₀, w542434⟩ := w833363
  by_cases hU : Nontrivial (w024410 𝓜 c)
  swap
  · refine ⟨0, fun _ => Submodule.zero_mem _, fun S _ _ T Θ v w167635 => ?_⟩
    rcases subsingleton_or_nontrivial S with hS' | hS'
    · exact Subsingleton.elim _ _
    obtain ⟨φ, -, -⟩ := w869573 𝓜 c w167635
    exact absurd φ.domain_nontrivial hU
  obtain ⟨w402835, w938855, w423507, w592696⟩ := w449601 𝓜 c hM hc
  set w456326 := w543462 𝓜 c with hTU
  set w441057 := w328019 𝓜 c with hcU
  set w930615 := AdjoinRoot.root (w641308 𝓜 c) with hθ₀
  set D := w021680 w441057 w456326 𝓜.dl with w134855
  have hD : IsUnit D := w592696.1
  have hD0 : IsUnit (D.coeff 0) := by
    simpa [WittVector.constantCoeff_apply] using hD.map
        (WittVector.constantCoeff (p := p) (R := w024410 𝓜 c))
  set u : w024410 𝓜 c := ↑hD0.unit⁻¹ with w657862
  have w913254 : D.coeff 0 * u = 1 := hD0.mul_val_inv
  set x : Option (Fin s) → WittVector p (w024410 𝓜 c) :=
      fun o => o.elim (WittVector.teichmuller p w930615) w456326 with hx
  set y : Option (Option (Fin s)) → WittVector p (w024410 𝓜 c) :=
      fun o => o.elim (WittVector.teichmuller p u) x with hy
  obtain ⟨-, -, -, -, hint, w031502, w602226, hsub⟩ := v748001.w953084 p (w702044 p) n _ (w024410 𝓜 c) y
  have hTy' : ∀ l, v748001.w130144 p (w702044 p) n y 1 (w456326 l) := fun l =>
    v748001.w870894 p (w702044 p) n y (some (some l))
  have w784033 : v748001.w130144 p (w702044 p) n y 1 (WittVector.teichmuller p w930615) :=
    v748001.w870894 p (w702044 p) n y (some none)
  have w182228 : v748001.w130144 p (w702044 p) n y 1 (WittVector.teichmuller p u) :=
    v748001.w870894 p (w702044 p) n y none
  have w382508 : v748001.w130144 p (w702044 p) n y ((1 : ℕ) : ℝ) (WittVector.teichmuller p w930615) := by
    rw [Nat.cast_one]; exact w784033
  have huy : v748001.w130144 p (w702044 p) n y ((1 : ℕ) : ℝ) (WittVector.teichmuller p u) := by
    rw [Nat.cast_one]; exact w182228
  have w924030 : ∀ i, v748001.w130144 p (w702044 p) n y 1 (w441057 i) := fun i => by
    have h := w421746 (n := n) y (c i) 1
    rw [Nat.cast_one] at h
    exact h
  have w318454 : ∀ l, v748001.w130144 p (w702044 p) n x 1 (w456326 l) := fun l =>
    v748001.w870894 p (w702044 p) n x (some l)
  have hcx : ∀ i, v748001.w130144 p (w702044 p) n x 1 (w441057 i) := fun i => by
    have h := w421746 (n := n) x (c i) 1
    rw [Nat.cast_one] at h
    exact h
  have w071935 : ∀ m : ℤ, v748001.w130144 p (w702044 p) n y g (m : WittVector p (w024410 𝓜 c)) := fun m =>
    w796526 (c := 0) (by simpa using hint m) (Nat.zero_le g)
  set w310518 := 𝓜.W.map (w021680 w441057 w456326) with w939007
  have w000035 : w310518.natDegree ≤ g := Polynomial.natDegree_map_le.trans w739831.1
  have w641534 : ∀ k, v748001.w130144 p (w702044 p) n y ((2 * g + 1 : ℕ) : ℝ) (w310518.coeff k) := fun k => by
    rw [w939007, Polynomial.coeff_map]
    exact w796526 (w568852 y w441057 w456326 w924030 hTy' _ (w739831.2 k).1) (by omega)
  have w013974 : w310518.eval w402835 = 0 := by rw [w939007, Polynomial.eval_map]; exact w592696.2.1
  have w577065 : w094771 I w441057 := w807605 (WittVector.map (algebraMap (w702044 p) (w024410 𝓜 c))) hc
  obtain ⟨-, -, w806057⟩ := w542434 (WittVector p (w024410 𝓜 c)) w441057 w456326 w402835 w938855 w577065 w592696.1 w592696.2.1 w592696.2.2
  have w738766 : (w938855 e₀).coeff 0 * ((Polynomial.derivative w310518).eval w402835).coeff 0 = 1 := by
    rw [w939007, Polynomial.derivative_map, Polynomial.eval_map, ← WittVector.mul_coeff_zero]
    change (w938855 e₀ * w930919 w441057 w456326 w402835 (Polynomial.derivative 𝓜.W)).coeff 0 = 1
    rw [w806057, WittVector.one_coeff_zero]
  have w378092 : ∀ a' : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ),
      (w930919 w441057 w456326 w402835 a').coeff 0 = (w930919 w441057 w456326
          (WittVector.teichmuller p w930615) a').coeff 0 := by
    intro a'
    have e1 := w417466 WittVector.constantCoeff w441057 w456326 w402835 a'
    have e2 := w417466 WittVector.constantCoeff w441057 w456326 (WittVector.teichmuller p w930615) a'
    simp only [WittVector.constantCoeff_apply] at e1 e2
    rw [e1, e2, w423507, WittVector.teichmuller_coeff_zero]
  have w489946 : (w938855 e₀).coeff 0 =
      u * (w930919 w441057 w456326 (WittVector.teichmuller p w930615) (𝓜.el e₀)).coeff 0 := by
    rw [← w378092, ← w592696.2.2 e₀, WittVector.mul_coeff_zero, ← mul_assoc, mul_comm u, w913254, one_mul]
  have w239111 : v748001.w130144 p (w702044 p) n y ((2 * g + 1 : ℕ) : ℝ)
      (WittVector.teichmuller p ((w938855 e₀).coeff 0)) := by
    rw [w489946, map_mul]
    have hz := w181832 (w489246 y w441057 w456326 w924030 hTy' (𝓜.el e₀) (w619103 e₀) w382508)
    exact w796526 (w602226 _ _ _ _ huy hz) (by omega)
  have w791381 : v748001.w130144 p (w702044 p) n y c₁ w402835 :=
    hR₁ p (w702044 p) _ (w024410 𝓜 c) y w310518 w402835 ((w938855 e₀).coeff 0) w000035 w641534 w013974 w738766
      (by rw [w423507]; exact w796526 w382508 (by omega)) w239111
  set w367326 : WittVector p (w024410 𝓜 c) := ↑hD.unit⁻¹ with w219030
  have w065424 : D * w367326 = 1 := hD.mul_val_inv
  have w737851 : w367326.coeff 0 = u := by
    apply hD0.mul_left_cancel
    rw [w913254, ← WittVector.mul_coeff_zero, w065424, WittVector.one_coeff_zero]
  set q : Polynomial (WittVector p (w024410 𝓜 c)) := Polynomial.C D * Polynomial.X - 1 with hq
  have w577688 : q.natDegree ≤ 1 := by rw [hq]; compute_degree
  have w686118 : ∀ k, v748001.w130144 p (w702044 p) n y g (q.coeff k) := by
    intro k
    have w215061 : v748001.w130144 p (w702044 p) n y g D := w568852 y w441057 w456326 w924030 hTy' _ w602629.1
    rw [hq, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_one, sub_eq_add_neg]
    have hA' : v748001.w130144 p (w702044 p) n y g (if k = 1 then D else 0) := by
      split_ifs
      · exact w215061
      · simpa using w071935 0
    have hB' : v748001.w130144 p (w702044 p) n y g (if k = 0 then 1 else 0) := by
      split_ifs
      · simpa using w071935 1
      · simpa using w071935 0
    exact (w031502 g _ _ hA' (w031502 g _ _ hB' hB').2).1
  have w834336 : q.eval w367326 = 0 := by simp [hq, w065424]
  have w705236 : u * ((Polynomial.derivative q).eval w367326).coeff 0 = 1 := by
    simp [hq, mul_comm u, w913254]
  have w519450 : v748001.w130144 p (w702044 p) n y c₂ w367326 :=
    hR₂ p (w702044 p) _ (w024410 𝓜 c) y q w367326 u w577688 w686118 w834336 w705236
      (by rw [w737851]; exact w796526 huy hg1) (w796526 huy hg1)
  have hvy : ∀ f, v748001.w130144 p (w702044 p) n y (c₂ + (g + g * c₁) : ℕ) (w938855 f) := by
    intro f
    have e : w938855 f = w367326 * w930919 w441057 w456326 w402835 (𝓜.el f) := by
      rw [← w592696.2.2 f, ← mul_assoc, mul_comm w367326, w065424, one_mul]
    rw [e]
    exact w602226 _ _ _ _ w519450 (w489246 y w441057 w456326 w924030 hTy' (𝓜.el f) (w619103 f) w791381)
  have w595624 : ev (w702044 p) _ w938855 P ∈ v748001.w714333 p (w702044 p) n y (((c₂ + (g + g * c₁)) * g : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    exact hsub Φ w938855 _ g hvy ⟨P, hP, rfl⟩
  have w252782 : v748001.w130144 p (w702044 p) n x g (WittVector.teichmuller p (D.coeff 0)) :=
    w181832 (w568852 x w441057 w456326 hcx w318454 _ w602629.1)
  have w005232 := v748001.w135057 p (w702044 p) n (Option (Fin s)) (w024410 𝓜 c) x (D.coeff 0) u g
    ((c₂ + (g + g * c₁)) * g) hn w913254 w252782 _ w595624
  set ω : Fin 𝓜.W.natDegree → v129527 (w702044 p) (fun _ : Fin s => n) := fun k =>
    w021680 (fun g => (C ((c g).coeff 0) : v129527 (w702044 p) fun _ : Fin s => n))
      (fun l => (X ⟨(l, 0), hn⟩ : v129527 (w702044 p) fun _ : Fin s => n)) (𝓜.W.coeff k) with hω
  have w541178 : ∀ k, ω k ∈ w271546 p _ (w702044 p) 1 (g * ((p : ℝ) / p ^ n)) := by
    intro k
    have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    have hq' : (0 : ℝ) ≤ (p : ℝ) / p ^ n := (div_pos hp (pow_pos hp n)).le
    refine w606670.2 fun d hd => (w606670.1 (w913250 hn _ _) d hd).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (w739831.2 k).1) hq'
  have w616402 : ∀ k : ℕ, ev (w702044 p) _ w456326 (w021680
      (fun g => (C ((c g).coeff 0) : v129527 (w702044 p) fun _ : Fin s => n))
      (fun l => (X ⟨(l, 0), hn⟩ : v129527 (w702044 p) fun _ : Fin s => n)) (𝓜.W.coeff k)) =
        w021680 (w561416 𝓜 c ∘ w246098 c) (w561416 𝓜 c ∘ w589787 p s) (𝓜.W.coeff k) := by
    intro k
    rw [← AlgHom.coe_toRingHom, w377777]
    have e1 : ((ev (w702044 p) (fun _ : Fin s => n) w456326 : v129527 (w702044 p) (fun _ : Fin s => n) →+* w024410 𝓜 c) ∘
        fun g => (C ((c g).coeff 0) : v129527 (w702044 p) fun _ : Fin s => n)) = w561416 𝓜 c ∘ w246098 c := by
      funext i; simp [w246098, w844112]
    have e2 : ((ev (w702044 p) (fun _ : Fin s => n) w456326 : v129527 (w702044 p) (fun _ : Fin s => n) →+* w024410 𝓜 c) ∘
        fun l => (X ⟨(l, 0), hn⟩ : v129527 (w702044 p) fun _ : Fin s => n)) = w561416 𝓜 c ∘ w589787 p s := by
      funext l
      simp [ev, w456326, w543462, w589787]
      exact MvPolynomial.aeval_X _ _
    rw [e1, e2]
  have hθ : w930615 ^ 𝓜.W.natDegree = -∑ k : Fin 𝓜.W.natDegree, ev (w702044 p) _ w456326 (ω k) * w930615 ^ (k : ℕ) := by
    have h0 := w157848 𝓜 c
    rw [w930919, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, 𝓜.monic.1.coeff_natDegree,
      map_one, one_mul] at h0
    simp only [hω, w616402]
    rw [← Finset.sum_range (fun k => w021680 (w561416 𝓜 c ∘ w246098 c) (w561416 𝓜 c ∘ w589787 p s)
      (𝓜.W.coeff k) * w930615 ^ k)]
    linear_combination h0
  obtain ⟨A, hA, w459112⟩ := w097619 ω w541178 hθ w005232
  refine ⟨A, fun j => w606670.2 fun d hd => (w606670.1 (hA j) d hd).trans ?_,
      fun S _ _ T Θ v w167635 => ?_⟩
  · have h := hbound
    have h' : ((g : ℝ) + 1) * (((g + 1) * ((c₂ + (g + g * c₁)) * g) : ℕ) : ℝ) ≤ (G' g : ℝ) := by
      exact_mod_cast h
    exact h'
  rcases subsingleton_or_nontrivial S with hS' | hS'
  · exact Subsingleton.elim _ _
  have : CharP S p := w890927 (algebraMap (w702044 p) S)
  obtain ⟨φ, hφ, w543679⟩ := w869573 𝓜 c w167635
  set cS : γ → WittVector p S := fun g => WittVector.map (algebraMap (w702044 p) S) (c g) with w234599
  have hf : ∀ k, φ (algebraMap (w702044 p) (w024410 𝓜 c) k) = algebraMap (w702044 p) S k := fun k => by
    rw [← w844112, hφ, eval₂_C]
  have hP' : WittVector.map φ ∘ w441057 = cS := by
    funext g; ext j; simp [w441057, w328019, cS, WittVector.map_coeff, hf]
  have hC : WittVector.map φ ∘ w456326 = T := by
    funext i; ext j; simp [w456326, w543462, WittVector.map_coeff, hφ]
  have hS2 := w232533 𝓜 (WittVector.map φ) w592696
  rw [hP', hC] at hS2
  have hΘ : WittVector.map φ w402835 = Θ := by
    refine w938952 (𝓜.W.map (w021680 cS T)) ?_ ?_ ?_ ?_
    · rw [Polynomial.eval_map]; exact w167635.2.1
    · rw [Polynomial.eval_map]; exact hS2.2.1
    · rw [WittVector.map_coeff, w423507, w543679]
    · rw [Polynomial.derivative_map, Polynomial.eval_map]
      have w338353 : w094771 I cS := w807605 (WittVector.map (algebraMap (w702044 p) S)) hc
      exact ((hM (WittVector p S) cS T Θ v w338353 w167635.1 w167635.2.1 w167635.2.2).1).map
        WittVector.constantCoeff
  have w573381 : (fun f => WittVector.map φ (w938855 f)) = v := by
    funext f
    apply w167635.1.mul_left_cancel
    rw [w167635.2.2 f]
    have := hS2.2.2 f
    rw [hΘ] at this
    exact this
  have hD' : φ (D.coeff 0) = (w021680 cS T 𝓜.dl).coeff 0 := by
    rw [← WittVector.map_coeff, w134855, w377777, hP', hC]
  have key := congrArg φ w459112
  simp only [map_mul, map_pow, map_sum] at key
  rw [hD', w543679, ← w201548 φ hf w938855 P, w573381] at key
  simp only [← w201548 φ hf w456326, show (fun l => WittVector.map φ (w456326 l)) = T from hC] at key
  exact key

end w439130.V.v817492

end

end

section

noncomputable section
namespace w439130.V.v817492
open w357961 w357961.w560388.w846893 MvPolynomial w439130.V.v621234 w439130.V.v817492.w384654
open w439130.w966260.Core (v827334 w647678)
open w357961.w080701 (w702044)

section w384654
variable {p : ℕ} [Fact p.Prime] {γ Φ : Type} {s : ℕ} (𝓜 : v827334 γ s Φ Unit)
  (c : γ → WittVector p (w702044 p)) (n : ℕ) (hn : 0 < n)

private theorem w139873 (i : Fin (w117076 (w197318 𝓜 c)).length) :
    Fact (Irreducible (w381131 (w702044 p) s n (w197318 𝓜 c) hn i)) :=
  ⟨w312534 (w702044 p) s n (w992002 𝓜 c) hn i⟩

private abbrev w427834 (i : Fin (w117076 (w197318 𝓜 c)).length) : Type :=
  AdjoinRoot (w381131 (w702044 p) s n (w197318 𝓜 c) hn i)

private def w837017 (i : Fin (w117076 (w197318 𝓜 c)).length) :
    w084030 (w702044 p) s n →ₐ[w702044 p] w427834 𝓜 c n hn i :=
  ((Algebra.ofId (w856303 (w702044 p) s n) (w427834 𝓜 c n hn i)).restrictScalars (w702044 p)).comp
    (IsScalarTower.toAlgHom (w702044 p) (w084030 (w702044 p) s n) (w856303 (w702044 p) s n))

private def w175196 (i : Fin (w117076 (w197318 𝓜 c)).length) :
    w300491 p (Fin s) (w427834 𝓜 c n hn i) :=
  fun l => WittVector.mk p fun j => if h : j < n then w837017 𝓜 c n hn i (X ⟨(l, j), h⟩) else 0

private theorem w646673 (i : Fin (w117076 (w197318 𝓜 c)).length) :
    ev (w702044 p) (fun _ : Fin s => n) (w175196 𝓜 c n hn i) = w837017 𝓜 c n hn i :=
  MvPolynomial.algHom_ext fun w => by
    simp [ev, w175196, w.2]
    rfl

private theorem w289494 (i : Fin (w117076 (w197318 𝓜 c)).length) :
    Function.Injective (w837017 𝓜 c n hn i) := by
  have := w139873 𝓜 c n hn i
  intro x y h
  apply IsFractionRing.injective (w084030 (w702044 p) s n) (w856303 (w702044 p) s n)
  exact (algebraMap (w856303 (w702044 p) s n) (w427834 𝓜 c n hn i)).injective h

private theorem w808554 (i : Fin (w117076 (w197318 𝓜 c)).length) :
    w679184 (w175196 𝓜 c n hn i) = (w837017 𝓜 c n hn i).comp (v545052 (w702044 p) s n hn) :=
  MvPolynomial.algHom_ext fun l => by
    simp [w679184, w175196, hn, v545052, w614688]

private theorem w325023 (i : Fin (w117076 (w197318 𝓜 c)).length) :
    ((w749530 (w197318 𝓜 c) i).map
      (w679184 (w175196 𝓜 c n hn i) :
        MvPolynomial (Fin s) (w702044 p) →+* w427834 𝓜 c n hn i)).eval
        (AdjoinRoot.root _) = 0 := by
  have e : (w679184 (w175196 𝓜 c n hn i) :
      MvPolynomial (Fin s) (w702044 p) →+* w427834 𝓜 c n hn i) =
      (AdjoinRoot.of _).comp (w526226 (w702044 p) s n hn) := by
    rw [w808554]
    exact RingHom.ext fun x => rfl
  rw [e, ← Polynomial.map_map, Polynomial.eval_map]
  exact AdjoinRoot.eval₂_root _

end w384654

theorem w473688 : w657308 := by
  intro γ Φ _ _ s 𝓜 I n g hV hn p _ c hc
  obtain ⟨hM, hC, hB⟩ := hV
  obtain ⟨a, a', _, _, hCe⟩ := hC
  by_cases hd : w483732 𝓜 c = 0
  · refine ⟨0, fun _ => w702044 p, fun _ => inferInstance, fun _ => inferInstance, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun Ω' _ _ T' w223361 v' h _ => ?_⟩
    exfalso
    have h0 : (w021680 (w207823 c Ω') T' 𝓜.dl).coeff 0 = 0 := by
      rw [w029034]
      change w679184 T' (w483732 𝓜 c) = 0
      rw [hd, map_zero]
    have h1 := h.1.map WittVector.constantCoeff
    rw [WittVector.constantCoeff_apply] at h1
    exact not_isUnit_zero (h0 ▸ h1)
  set q := w197318 𝓜 c with w603913
  have hq : q.Monic := w992002 𝓜 c
  have inst : ∀ i, Fact (Irreducible (w381131 (w702044 p) s n q hn i)) := w139873 𝓜 c n hn
  have hex : ∀ i, ∃ (Θ : WittVector p (w427834 𝓜 c n hn i))
      (v : w300491 p Φ (w427834 𝓜 c n hn i)), Θ.coeff 0 = AdjoinRoot.root _ ∧
        w281707 𝓜 p c (w175196 𝓜 c n hn i) Θ v := fun i =>
    w368710 𝓜 hM hc _ _
      (by
        rw [w808554, AlgHom.comp_apply]
        intro h0
        have h1 : v545052 (w702044 p) s n hn (w483732 𝓜 c) = 0 :=
          w289494 𝓜 c n hn i (by rw [h0, map_zero])
        exact hd (w793371 (w702044 p) s n hn (by rw [h1, map_zero])))
      (by
        rw [show (w197318 𝓜 c).map (w679184 (w175196 𝓜 c n hn i) :
            MvPolynomial (Fin s) (w702044 p) →+* w427834 𝓜 c n hn i) =
              (w749530 q i * w810337 q i).map (w679184 (w175196 𝓜 c n hn i) :
                MvPolynomial (Fin s) (w702044 p) →+* w427834 𝓜 c n hn i) by rw [w638160 hq i],
          Polynomial.map_mul, Polynomial.eval_mul, w325023, zero_mul])
  choose Θ v w423507 w167635 using hex
  let G : Option (Fin s) → MvPolynomial Φ (w702044 p) :=
    fun o => o.elim (X a - X a') fun l => X (𝓜.fr 𝓜.root l)
  have hG : ∀ o, (G o).totalDegree ≤ 1 := by
    intro o
    cases o with
    | none => exact (totalDegree_sub _ _).trans (by simp [totalDegree_X])
    | some l => simp [G, totalDegree_X]
  have w940473 : ∀ i, w094771 I (w207823 c (w427834 𝓜 c n hn i)) := fun i =>
    w807605 (WittVector.map (algebraMap (w702044 p) (w427834 𝓜 c n hn i))) hc
  have w107972 : ∀ i j, aeval (fun f => (v j f).coeff 0)
      (bind₁ G ((optionEquivLeft (w702044 p) (Fin s)).symm (w810337 q i))) =
        ((w810337 q i).map (w679184 (w175196 𝓜 c n hn j) :
          MvPolynomial (Fin s) (w702044 p) →+* _)).eval ((Θ j).coeff 0) := by
    intro i j
    obtain ⟨-, -, hfr, -, -⟩ := hM _ _ _ _ _ (w940473 j) (w167635 j).1 (w167635 j).2.1 (w167635 j).2.2
    have w775492 := (hCe _ _ _ _ _ (w940473 j) (w167635 j).1 (w167635 j).2.1 (w167635 j).2.2).1
    rw [aeval_bind₁]
    have hy : (fun o => aeval (fun f => (v j f).coeff 0) (G o)) =
        fun o => o.elim ((Θ j).coeff 0) fun l => (w175196 𝓜 c n hn j l).coeff 0 := by
      funext o
      cases o with
      | none =>
        have := congrArg WittVector.constantCoeff w775492
        rw [map_sub] at this
        simpa [G] using this
      | some l => simp [G, hfr l]
    rw [hy, w325627]
    rfl
  refine ⟨(w117076 q).length, w427834 𝓜 c n hn, fun i => inferInstance,
    fun i => inferInstance, w175196 𝓜 c n hn, Θ, v,
    fun i => bind₁ G ((optionEquivLeft (w702044 p) (Fin s)).symm (w810337 q i)),
    fun i => ⟨w167635 i, ?_, ?_, fun j => ?_⟩, ?_⟩
  · rw [w646673]; exact w289494 𝓜 c n hn i
  · refine (w302445 G hG _).trans ?_
    have hsym := w144276 q g (Polynomial.natDegree_map_le.trans hB.2.2.1.1)
      (fun k => by
        rw [w603913, w197318, Polynomial.coeff_map]
        exact (w287628 _ _).trans (hB.2.2.1.2 k).1)
    have hne1 : (optionEquivLeft (w702044 p) (Fin s)).symm (w749530 q i) ≠ 0 := fun h =>
      (w657295 hq i).ne_zero
        ((optionEquivLeft (w702044 p) (Fin s)).symm.injective (h.trans (map_zero _).symm))
    have hne2 : (optionEquivLeft (w702044 p) (Fin s)).symm (w810337 q i) ≠ 0 := fun h =>
      (Polynomial.monic_prod_of_monic _ _ fun k _ => w657295 hq k).ne_zero
        ((optionEquivLeft (w702044 p) (Fin s)).symm.injective (h.trans (map_zero _).symm))
    rw [← w638160 hq i, map_mul, totalDegree_mul_of_isDomain hne1 hne2] at hsym
    omega
  · rw [w107972]
    by_cases hij : i = j
    · subst hij
      simp only [iff_true]
      intro h0
      have hu := ((hM _ _ _ _ _ (w940473 i) (w167635 i).1 (w167635 i).2.1 (w167635 i).2.2).1).map
        WittVector.constantCoeff
      rw [WittVector.constantCoeff_apply, w771447, ← Polynomial.derivative_map,
        ← Polynomial.derivative_map] at hu
      change IsUnit (Polynomial.eval _ (Polynomial.derivative (q.map _))) at hu
      rw [← w638160 hq i, Polynomial.map_mul, Polynomial.derivative_mul, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_mul, h0, w423507 i, w325023] at hu
      simp at hu
    · simp only [hij, iff_false, not_not]
      rw [w810337, Polynomial.map_prod, Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩) ?_
      rw [w423507 j]
      exact w325023 𝓜 c n hn j
  · intro Ω' _ _ T' w223361 v' h hinj
    have w101662 : w094771 I (w207823 c Ω') :=
      w807605 (WittVector.map (algebraMap (w702044 p) Ω')) hc
    obtain ⟨w546083, v'', h'', w439976, hv''⟩ := w836453 𝓜 hM hc hn h
    let μ : w856303 (w702044 p) s n →ₐ[w702044 p] Ω' := IsFractionRing.liftAlgHom hinj
    have hμ : ∀ x, μ (algebraMap (w084030 (w702044 p) s n) (w856303 (w702044 p) s n) x) =
        ev (w702044 p) (fun _ : Fin s => n) T' x := fun x => by
      simp [μ]
    have hβ : (ev (w702044 p) (fun _ : Fin s => n) T').comp (v545052 (w702044 p) s n hn) = w679184 T' :=
      MvPolynomial.algHom_ext fun l => by
        rw [AlgHom.comp_apply, v545052, rename_X, w679184, aeval_X, ev]
        exact aeval_X _ _
    have w547309 : (q.map (w679184 T' : MvPolynomial (Fin s) (w702044 p) →+* Ω')).eval (w223361.coeff 0) =
        0 := by
      have := congrArg (fun x : WittVector p Ω' => x.coeff 0) h.2.1
      simp only [WittVector.zero_coeff] at this
      rw [← this]
      exact (w771447 c T' w223361 𝓜.W).symm
    rw [← w665856 hq, Polynomial.map_prod, Polynomial.eval_prod,
      Finset.prod_eq_zero_iff] at w547309
    obtain ⟨i, -, hi⟩ := w547309
    have hcomp : (μ : w856303 (w702044 p) s n →+* Ω').comp (w526226 (w702044 p) s n hn) =
        (w679184 T' : MvPolynomial (Fin s) (w702044 p) →+* Ω') := by
      rw [← hβ]
      exact RingHom.ext fun x => hμ _
    have w432456 : Polynomial.eval₂ (μ : w856303 (w702044 p) s n →+* Ω') (w223361.coeff 0)
        (w381131 (w702044 p) s n q hn i) = 0 := by
      rw [w381131, Polynomial.eval₂_map, hcomp, ← Polynomial.eval_map]
      exact hi
    let χ := AdjoinRoot.liftAlgHom (w381131 (w702044 p) s n q hn i) μ (w223361.coeff 0) w432456
    have w756915 : ∀ x, χ (w837017 𝓜 c n hn i x) = ev (w702044 p) (fun _ : Fin s => n) T' x := fun x => by
      rw [← hμ]
      exact AdjoinRoot.lift_of w432456
    have w712017 : χ (AdjoinRoot.root _) = w223361.coeff 0 := AdjoinRoot.lift_root w432456
    refine ⟨i, χ, fun f j hj => ?_⟩
    have hP : WittVector.map (χ : w427834 𝓜 c n hn i →+* Ω') ∘
        w207823 c (w427834 𝓜 c n hn i) = w207823 c Ω' := by
      funext g'
      ext k
      simp [WittVector.map_coeff]
    have hT : WittVector.map (χ : w427834 𝓜 c n hn i →+* Ω') ∘ w175196 𝓜 c n hn i =
        w608097 n T' := by
      funext l
      ext k
      simp only [Function.comp_apply, WittVector.map_coeff, w175196, w608097]
      by_cases hk : k < n
      · simp only [hk, dite_true, ite_true, WittVector.coeff_mk]
        rw [RingHom.coe_coe, w756915, ev]
        exact aeval_X _ _
      · simp [hk]
    have w489992 := w232533 𝓜 (WittVector.map (χ : w427834 𝓜 c n hn i →+* Ω')) (w167635 i)
    rw [hP, hT] at w489992
    have : CharP Ω' p := charP_of_injective_ringHom (algebraMap (w702044 p) Ω').injective p
    have w670892 : WittVector.map (χ : w427834 𝓜 c n hn i →+* Ω') (Θ i) = w546083 := by
      refine w938952 (𝓜.W.map (w021680 (w207823 c Ω') (w608097 n T'))) ?_ ?_ ?_ ?_
      · rw [Polynomial.eval_map]; exact h''.2.1
      · rw [Polynomial.eval_map]; exact w489992.2.1
      · rw [WittVector.map_coeff, w423507 i, w439976]
        exact w712017.symm
      · rw [Polynomial.derivative_map, Polynomial.eval_map]
        exact ((hM _ _ _ _ _ w101662 h''.1 h''.2.1 h''.2.2).1).map WittVector.constantCoeff
    have w058217 : WittVector.map (χ : w427834 𝓜 c n hn i →+* Ω') (v i f) = v'' f := by
      apply h''.1.mul_left_cancel
      rw [h''.2.2 f, ← w670892]
      exact w489992.2.2 f
    rw [← hv'' f j hj, ← w058217, WittVector.map_coeff]
    rfl

end w439130.V.v817492

end

end
