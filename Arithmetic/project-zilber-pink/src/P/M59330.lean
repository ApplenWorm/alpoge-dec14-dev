import P.M47199
import P.M20525

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace w581521.w975152.K
open Matrix Polynomial w581521.L
open Lie (w059037 v298013)
open NormedSpace (exp)
open w245920 (w704041 w704268)
open w851932 (v050344 One)
variable {D : w063846} {μ : w295602 D.n ℂ} {n k d : ℕ} {R : w427199 d (w704041 D.n ℂ)} {w214359 : w295602 D.n ℂ →ₗ[ℂ] w427199 d ℂ} {P P' W W' : w427199 D.n ℂ}

def w514042 (R : w427199 d (w704041 n ℂ)) (g : w427199 n ℂ) : ℕ ⊕ ℕ → ℂ := Sum.elim (fun j => (g ^ j).trace) fun j => (R.map (w382967 · g) ^ j).trace
def w284578 (J : Fin d → Fin k → Fin n) : ℕ ⊕ ℕ → MvPolynomial (Fin n) ℂ :=
  Sum.elim (fun j => ∑ i, .X i ^ j) fun j => ∑ s, (∏ l, .X (J s l)) ^ j
def rel (T : Set (Fin n → ℤ)) : Ideal (MvPolynomial (Fin n) ℂ) :=
  .span {f | ∃ m m' : Fin n → ℕ, (fun i => (m i : ℤ) - m' i) ∈ T ∧ f = ∏ i, .X i ^ m i - ∏ i, .X i ^ m' i}
theorem w363963 (R : w427199 d (w704041 n ℂ)) (F : MvPolynomial (ℕ ⊕ ℕ) ℂ) : ∃ Q, ∀ g, w382967 Q g = F.eval (w514042 R g) :=
  have k : ∀ {d} (M : w427199 d (w704041 n ℂ)) g (j : ℕ), w382967 (M ^ j).trace g = (M.map (w382967 · g) ^ j).trace := fun M g j =>
    (AddMonoidHom.map_trace (MvPolynomial.eval _) _).trans (congrArg trace (map_pow (RingHom.mapMatrix _) M j))
  ⟨F.aeval (Sum.elim (fun j => (of (fun a b => .X (a, b)) ^ j).trace) fun j => (R ^ j).trace), fun g =>
    (MvPolynomial.comp_aeval_apply _ (MvPolynomial.aeval _) F).trans (congrArg (F.eval ·) (funext (Sum.forall.2
      ⟨fun j => (k _ g j).trans (congrArg (fun M : w427199 n ℂ => (M ^ j).trace) (Matrix.ext fun _ _ => by simp [w382967])), k R g⟩)))⟩
theorem w473046 {A : w427199 n ℂ} {B : w427199 d ℂ} {G : Matrix (Fin n) (Fin d) ℂ} (h : A * G = G * B) (z : ℂ) : v116123 A z * G = G * v116123 B z := by
  simp only [v116123, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, w119670 h, h,
    Matrix.one_mul, Matrix.mul_one]
theorem w627999 (A : w427199 n ℂ) (z : ℂ) : v116123 (-A) z = v116123 A z⁻¹ := by
  simp only [v116123, neg_sq, inv_inv, sub_neg_eq_add, ← sub_eq_add_neg, add_right_comm]

section
variable (r : w765278 D.L μ k R w214359)
include r
theorem w813837 : R.map (w382967 · 1) = 1 := by simpa only [w611040, map_zero, NormedSpace.exp_zero] using r.ex 0
theorem w331020 (m : W ∈ w300119 D.L) (m' : W' ∈ w300119 D.L) (w : W * W' = 1) {g : w427199 D.n ℂ} (a : g ∈ w300119 D.L) : w514042 R (W' * g * W) = w514042 R g := by
  have k : ∀ {d} {W W' : w427199 d ℂ}, W * W' = 1 → ∀ g (j : ℕ), ((W' * g * W) ^ j).trace = (g ^ j).trace := fun w g j =>
    (congrArg trace (Units.conj_pow' ⟨_, _, w, mul_eq_one_comm.1 w⟩ g j)).trans
      ((trace_mul_cycle _ _ _).trans (congrArg trace ((congrArg (· * _) w).trans (one_mul _))))
  refine funext (Sum.forall.2 ⟨k w g, fun j => ?_⟩)
  rw [w514042, r.mul _ (mul_mem m' a), r.mul _ m']
  exact k ((r.mul _ m _).symm.trans (w ▸ w813837 r)) _ j
variable (u : P' * P = 1) {g : w295602 D.n ℂ} (m : P * diagonal g * P' ∈ w300119 D.L)
include u m
theorem w648953 : ∃ (S S' : w427199 d ℂ) (J : Fin d → Fin k → Fin D.n), S' * S = 1 ∧
    R.map (w382967 · (P * diagonal g * P')) = S * diagonal (fun s => ∏ l, g (J s l)) * S' ∧
    ∀ s, MvPolynomial.eval g (w284578 J s) = w514042 R (P * diagonal g * P') s := by
  obtain ⟨S, S', b, v, e, f⟩ := v930599 (s := Finset.univ.image fun J : Fin k → Fin D.n => ∏ l, g (J l)) ((r.wt P P' g 0 _ 0 u m
    (w611040.trans (map_zero (v201174 u)).symm) fun J => (eval_prod _ _ _).trans ((Finset.prod_eq_zero (Finset.mem_image_of_mem _
      (Finset.mem_univ J)) (by simp [eval_prod])).trans (by simp))).trans (map_zero w214359))
  choose J _ w513829 using fun s => Finset.mem_image.1 (f s)
  obtain rfl := funext w513829
  refine ⟨S, S', J, v, e, Sum.forall.2 ⟨fun j => ?_, fun j => ?_⟩⟩ <;> simp [w514042, w284578, e, w524589 u, w524589 v, w788543 u, w788543 v]
theorem w692204 {S S' : w427199 d ℂ} {J : Fin d → Fin k → Fin D.n} (v : S' * S = 1)
    (e : R.map (w382967 · (P * diagonal g * P')) = S * diagonal (fun s => ∏ l, g (J s l)) * S') {w : w295602 D.n ℤ} {h : w295602 D.n ℂ}
    (a : ad D.L ℂ h = P * diagonal (fun i => (w i : ℂ)) * P') (f : ∀ m m' : Fin D.n → ℕ, ∏ i, g i ^ m i = ∏ i, g i ^ m' i →
      ∏ i, Complex.exp (w i) ^ m i = ∏ i, Complex.exp (w i) ^ m' i) :
    (k : ℂ) ∈ spectrum ℂ (w214359 h) ↔ ∃ s, ∏ l, Complex.exp (w (J s l)) = Complex.exp k := by
  have w785716 : (fun J : Fin k → Fin D.n => ∑ l, (w (J l) : ℂ)).FactorsThrough fun J => ∏ l, g (J l) := fun J J' e => by
    have := (v454453 J).trans ((f _ _ ((v454453 J).symm.trans (e.trans (v454453 J')))).trans (v454453 J').symm)
    simp only [← Complex.exp_sum, ← Int.cast_sum] at this ⊢
    rw [w980223 this]
  obtain ⟨q, hq⟩ := w597172 .univ (fun J : Fin k → Fin D.n => ∏ l, g (J l)) 
    (Function.extend (fun J : Fin k → Fin D.n => ∏ l, g (J l)) (fun J => ∑ l, (w (J l) : ℂ)) 0)
  replace hq := fun J => (hq J (Finset.mem_univ J)).trans (w785716.extend_apply _ J)
  rw [← r.wt P P' g _ q h u m a hq, e, w192080 v, w506992 v]
  simp only [hq, ← Complex.exp_sum, ← Int.cast_sum, ← Int.cast_natCast (R := ℂ) k]
  exact exists_congr fun s => ⟨congrArg _, fun e => congrArg _ (w980223 e)⟩
theorem v233583 (a : w792351 D.L μ) {N : ℕ} (t : ∀ m m' : Fin D.n → ℕ, (∏ i, g i ^ m i) ^ N = (∏ i, g i ^ m' i) ^ N →
    ∏ i, g i ^ m i = ∏ i, g i ^ m' i) : ∃ J : Fin d → Fin k → Fin D.n,
    (∀ s, MvPolynomial.eval g (w284578 J s) = w514042 R (P * diagonal g * P') s) ∧ ∀ x : w295602 D.n ℂ, (∀ m m' : Fin D.n → ℕ,
      ∏ i, g i ^ m i = ∏ i, g i ^ m' i → ∏ i, x i ^ m i = ∏ i, x i ^ m' i) →
      (∀ s, MvPolynomial.eval x (w284578 J s) = w514042 R (exp (ad D.L ℂ μ)) s) → ∃ h, w773707 (w059037 D.L ℂ) μ h ∧ ∀ W W' Q,
        (∀ i, w382967 Q (W * ((P * diagonal g * P') ^ N) ^ i * W') = 0) → ∀ z, z ≠ 0 → w382967 Q (W * v116123 (ad D.L ℂ h) z * W') = 0 := by
  obtain ⟨S, S', J, v, e, f⟩ := w648953 r u m
  refine ⟨J, f, fun x b c => ?_⟩
  obtain ⟨P₀, w232954, w, u₀, e₀, w247127⟩ := w894521 a
  have m₀ := w564968 μ
  rw [e₀, w819982 u₀] at m₀ c
  obtain ⟨S₀, S₀', J₀, v₀, e₁, f₀⟩ := w648953 r u₀ m₀
  obtain ⟨p1, p2⟩ := v844016 (a := x) (b := fun i => Complex.exp (w i)) fun j => by simpa [w284578] using (c (.inl j)).trans (f₀ _).symm
  choose π hπ using p2
  obtain rfl := funext hπ
  have z : ∀ m m' : Fin D.n → ℕ, ∏ i, g i ^ m i = ∏ i, g i ^ m' i → ∑ i, m i * w (π i) = ∑ i, m' i * w (π i) := fun m m' k =>
    w980223 (by simpa only [Int.cast_sum, Complex.exp_sum, Int.cast_mul, Int.cast_natCast, Complex.exp_nat_mul] using b m m' k)
  obtain ⟨h, w766643⟩ := tor u (c := fun i => w (π i)) (w857745 m).1 fun i j l k => by
    have := z (Pi.single i 1 + Pi.single j 1) (Pi.single l 1) (by
      simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]; simpa [Pi.single_apply] using k)
    exact_mod_cast (by simpa [add_mul, Finset.sum_add_distrib, Pi.single_apply] using this : w (π i) + w (π j) = w (π l))
  refine ⟨h, r.top.2 h ?_ ?_ ((w692204 r u m v e w766643.symm b).2 ?_), fun W W' Q k y w253539 => ?_⟩
  · rw [w792351, ← w766643, w524589 u]
    exact congrArg (v201174 u) (funext fun i => by rcases w247127 (π i) with e | e | e <;> norm_num [e])
  · rw [← w766643, e₀, w524589 u, w524589 u₀, w788543 u, w788543 u₀]
    simpa only [w980223.extend_apply, Pi.pow_apply] using p1 (Function.extend (fun i : ℤ => Complex.exp i) (fun i => (i : ℂ) ^ 2) 0)
  · obtain ⟨s, e⟩ := (w692204 r u₀ m₀ v₀ e₁ e₀ fun _ _ => id).1 r.top.1
    exact e ▸ (v844016 (a := fun s => ∏ l, Complex.exp (w (J₀ s l))) (b := fun s => ∏ l, Complex.exp (w (π (J s l)))) fun j => by
      simpa [w284578] using (f₀ (.inr j)).trans (c _).symm).2 s
  have : v116123 (ad D.L ℂ h) y = P * diagonal (fun i => Complex.exp (w (π i) * Complex.log y)) * P' := by
    rw [← w766643, show P * _ * P' = v201174 u fun i => w (π i) from rfl, v116123, ← map_one (v201174 u)]
    simp only [← map_pow, ← map_add, ← map_sub, ← map_smul]
    exact congrArg (v201174 u) (funext fun i => by
      rcases w247127 (π i) with e | e | e <;> simp [e, Complex.exp_neg, Complex.exp_log w253539] <;> ring)
  rw [this, ← mul_assoc, ← mul_assoc, mul_assoc _ P']
  refine v954721 (b := g ^ N) (fun m m' k => ?_) fun j => by
    simp only [w524589 u] at k; simpa only [mul_assoc, w382967] using k j
  simp only [← Complex.exp_nat_mul, ← Complex.exp_sum, ← mul_assoc, ← Finset.sum_mul]
  exact_mod_cast congrArg (fun i : ℤ => Complex.exp (i * Complex.log y)) (z m m' (t m m' (by
    simpa only [← Finset.prod_pow, Pi.pow_apply, pow_right_comm _ N] using k)))
end

def w874362 {p : ℕ} [Fact p.Prime] (j : ℚ_[p] →+* ℂ) : w427199 n ℤ_[p] →+* w427199 n ℂ := (j.comp PadicInt.Coe.ringHom).mapMatrix
theorem w883293 {A : Type} [CommRing A] (φ : A →+* ℂ) {L : w148367 n} {L' : w148367 d} {g : Matrix (Fin d) (Fin n) A}
    (h : ∀ x, g * ad L A x = ad L' A (g *ᵥ x) * g) (x : w295602 n ℂ) : g.map φ * ad L ℂ x = ad L' ℂ (g.map φ *ᵥ x) * g.map φ := by
  rw [← Finset.univ_sum_single x, mulVec_sum, w963047, w963047, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_one (x i), ← smul_eq_mul, Pi.single_smul', mulVec_smul, w758509, w758509, Matrix.mul_smul, Matrix.smul_mul]
  refine congrArg _ (Matrix.ext fun a b => ?_)
  simpa [ad, Matrix.mul_apply, Matrix.sum_apply, Pi.single_apply] using congrArg φ (congrFun₂ (h (Pi.single i 1)) a b)

theorem w750584 {σ τ : Type} (x : τ → ℂ) (f : σ → MvPolynomial τ ℂ) (F : MvPolynomial σ ℂ) :
    (F.aeval f).eval x = F.eval fun s => (f s).eval x := MvPolynomial.comp_aeval_apply _ (MvPolynomial.aeval x) F
theorem w759149 {p : ℕ} [Fact p.Prime] (j : ℚ_[p] →+* ℂ) {a : w427199 D.n ℤ_[p]} (h : v298013 D.L a) : v298013 D.L (v950947 j a) :=
  show v298013 D.L (w874362 j a) from ⟨h.1.map _, w883293 _ h.2⟩
theorem w038255 : w187891 := fun fin ty w408590 tan w548667 ex rep inr cls w283685 S w124499 w710418 D w996693 r₀ _ r2 y k w942729 hk l fl w560522 => by
  classical
  obtain ⟨c, r, k₁, w575353, f1, w124499⟩ := w124499 D w996693 r₀ r2 y k w942729 hk
  obtain ⟨p, w679522, j, θ, ε, -, h1, h2⟩ := w710418 D w996693 y k hk 1 one_pos
  obtain ⟨-, E, f2, hE⟩ := fin D _ k y hk (p ^ 2) (pow_pos w679522.1.pos 2)
  obtain ⟨ρ, a1, a2⟩ := w283685 D _ k y p hk
  obtain ⟨ρ', a3, -⟩ := w283685 D _ k y l hk
  have w085608 := hk.2.1
  have c0 := w066414 ((ex D).2.1 y hk.1).2
  obtain ⟨μ, e, w731638, sg⟩ : ∃ μ, ε • Complex.I • v337716 D.y₀ = μ ∧ w792351 D.L μ ∧ (μ = v665522 D.y₀ ∨ -μ = v665522 D.y₀) := by
    rcases Int.units_eq_one_or ε with rfl | rfl
    exacts [⟨_, by simp [v665522], w834115 (w088821 D.mem), .inr (neg_neg _)⟩, ⟨_, by simp [v665522], w088821 D.mem, .inl rfl⟩]
  rw [e] at h1
  suffices ∃ h, w773707 (w059037 D.L ℂ) μ h ∧ ∀ Q, (∀ σ a, v050344 k σ → w704268 (S.C D) σ y y a → w382967 Q (v950947 w560522 a) = 0) → ∀ z, z ≠ 0 →
      w382967 Q (v116123 (ad D.L ℂ h) z) = 0 from let ⟨h, a, b⟩ := this; sg.elim (fun e => ⟨h, c0.trans (e ▸ a), b⟩) fun e =>
    ⟨-h, c0.trans (e ▸ w797641 a), fun Q q z z0 => by rw [w846479, w627999]; exact b Q q _ (inv_ne_zero z0)⟩
  obtain ⟨κ, d, R, w214359, w460362⟩ := rep D μ w731638
  by_contra w571971
  choose F w459039 w367924 using fun τ : Set (Fin D.n → ℤ) × (Fin d → Fin κ → Fin D.n) => show ∃ F : MvPolynomial _ ℂ,
      F.eval (w514042 R (exp (ad D.L ℂ μ))) ≠ 0 ∧ (F.aeval (w284578 τ.2) ∈ rel τ.1 ∨ ∃ x, (∀ f ∈ rel τ.1, MvPolynomial.eval x f = 0) ∧
        ∀ s, MvPolynomial.eval x (w284578 τ.2 s) = w514042 R (exp (ad D.L ℂ μ)) s) from by_contra fun z => z ⟨1, by simp, .inr
    (w548667 _ _ _ _ (fun _ => rfl) fun F a => by_contra fun b => z ⟨F, b, .inl a⟩)⟩
  obtain ⟨Q, hQ⟩ := w363963 R (∏ τ ∈ (ty D.n c).toFinset ×ˢ .univ, F τ)
  have le : k ≤ k ⊔ k₁ ⊔ E := le_sup_left.trans le_sup_left
  have A : ∀ q (v : w692049.w793557 q), ¬ q ∣ r * p * l → One v (k ⊔ k₁ ⊔ E) → w382967 Q (v950947 j (ρ v.σ)) = 0 := fun q v nd o => by
    obtain ⟨e, N, δ, e0, w314287, d1, d2, d3, w485701⟩ := w124499 q v (fun h => nd ((h.mul_right _).mul_right _))
      (o.mono (le_sup_right.trans le_sup_left))
    have fx := (o.mono le).v062926
    obtain ⟨w747348, w583709, -, -⟩ := a1 _ fx
    obtain ⟨W, w247127, w187560⟩ := w485701 p j _ (fun h => nd (h ▸ (dvd_mul_left p r).mul_right l)) ((w747348 _).2 rfl)
    obtain ⟨V, v1, v2⟩ := w485701 l w560522 _ (fun h => nd (h ▸ dvd_mul_left l _)) (((a3 _ fx).1 _).2 rfl)
    obtain ⟨-, ⟨W', w850106, w⟩, -⟩ := w857745 w247127
    obtain ⟨v3, ⟨V', -, w490815⟩, w269817⟩ := w857745 v1
    have w408590 := w408590 _ p j (ρ v.σ) fun a b => (v740357 p).trans (by
      obtain ⟨u, m, c⟩ := (w747348 _).2 rfl
      simpa [one_apply] using dvd_add (c 2 a b) (Int.cast_dvd_cast (α := ℤ_[p]) _ _ (hE _ u (o.mono le_sup_right).v062926 m a b)))
    have m := inr D _ (w759149 j w583709) w408590
    generalize v950947 j (ρ v.σ) = γ at *
    obtain ⟨P₀, w232954, a, u₀, e₀, w425014⟩ := w031293 (A := v083616 δ) (d2.map (f := algebraMap ℚ ℂ)) (by
      rw [aeval_map_algebraMap]
      exact (aeval_algHom_apply (Algebra.ofId ℚ ℂ).mapMatrix δ _).trans ((congrArg _ (minpoly.aeval ℚ δ)).trans (map_zero _)))
    have a0 : ∀ i, a i ^ e ≠ 0 := fun i => pow_ne_zero _ fun z => spectrum.zero_notMem ℂ d1.1 (e₀ ▸ (w506992 u₀ a).ge ⟨i, z⟩)
    have e1 : (W' * γ * W) ^ N = v083616 δ ^ e := (Units.conj_pow' ⟨_, _, w, mul_eq_one_comm.1 w⟩ γ N).trans
      (show W' * _ * W = _ by rw [mul_assoc, ← w187560, ← mul_assoc, mul_eq_one_comm.1 w, one_mul])
    obtain ⟨P, P', g, u, e2, pa⟩ := v485831 u₀ w314287 a0 (e1.trans (e₀ ▸ w524589 u₀ a e))
    choose π hπ using pa
    have w586492 : ∀ i, g i ≠ 0 := fun i z => a0 _ ((hπ i).trans (by rw [z, zero_pow w314287.ne']))
    have w589363 := w732581 w408590 w586492 fun i => (spectrum.units_conjugate' (u := ⟨_, _, w, mul_eq_one_comm.1 w⟩)).le
      ((congrArg (spectrum ℂ) e2).ge ((w506992 u g).ge ⟨i, rfl⟩))
    have w857491 : ∀ (g : w295602 D.n ℂ) (ν : w295602 D.n ℤ) (N : ℕ), (∏ i, g i ^ ν i) ^ N = ∏ i, (g i ^ N) ^ ν i := fun g ν N => by
      rw [← Finset.prod_pow]; simp only [← _root_.zpow_natCast, ← _root_.zpow_mul, mul_comm]
    have w590779 : ∀ ν : w295602 D.n ℤ, IsOfFinOrder (∏ i, a (π i) ^ ν i) ↔ ∏ i, g i ^ ν i = 1 := fun ν =>
      have e : (∏ i, a (π i) ^ ν i) ^ e = (∏ i, g i ^ ν i) ^ N := by simp only [w857491, hπ]
      ⟨fun h => w589363 ν (.of_pow (e ▸ h.pow) w314287.ne'), fun h => isOfFinOrder_iff_pow_eq_one.2 ⟨_, e0, by rw [e, h, one_pow]⟩⟩
    obtain ⟨J, w630743, w367541⟩ := v233583 w460362 u (e2 ▸ mul_mem (mul_mem w850106 m) w247127) w731638 (N := N) fun s s' h => (w961977 w586492 s s').1 (w589363 _
      (isOfFinOrder_iff_pow_eq_one.2 ⟨_, w314287, (w857491 _ _ _).trans ((w961977 (fun i => pow_ne_zero N (w586492 i)) s s').2 (by
        simpa only [← Finset.prod_pow, pow_right_comm _ N] using h))⟩))
    rw [hQ, ← w331020 w460362 w247127 w850106 w m, e2, ← funext w630743, map_prod]
    have mem := (ty D.n c).mem_toFinset.2 ⟨q, minpoly ℚ δ, fun i => a (π i), v.hp.1, (natDegree_le_of_dvd (minpoly_dvd_charpoly δ)
      δ.charpoly_monic.ne_zero).trans_eq (δ.charpoly_natDegree_eq_dim.trans (Fintype.card_fin _)), d3,
        fun i => mem_rootSet'.2 ((mem_roots'.1 (w425014 _)).imp_right (eval_map_algebraMap _ _).symm.trans), rfl⟩
    refine Finset.prod_eq_zero (Finset.mk_mem_product mem (Finset.mem_univ J)) ?_
    rcases w367924 ({ν | IsOfFinOrder (∏ i, a (π i) ^ ν i)}, J) with h | ⟨x, x1, w838305⟩
    · rw [← w750584]
      refine RingHom.mem_ker.1 (Ideal.span_le.2 ?_ h)
      rintro _ ⟨s, s', h, rfl⟩
      simpa [sub_eq_zero] using (w961977 w586492 s s').1 ((w590779 _).1 h)
    obtain ⟨h, c1, c2⟩ := w367541 x (fun s s' h => by
      simpa [sub_eq_zero] using x1 _ (Ideal.subset_span ⟨s, s', (w590779 _).2 ((w961977 w586492 s s').2 h), rfl⟩)) w838305
    refine (w571971 ⟨_, c1.trans (w269817 h (w403913 c1 w731638).1), fun Q q z z0 => ?_⟩).elim
    rw [← mul_one (v116123 _ z), ← w490815, ← mul_assoc, w473046 (v3 h).symm]
    refine c2 V V' Q (fun i => ?_) z z0
    rw [← e2, e1, ← w119670 v2.symm, mul_assoc, w490815, mul_one, ← pow_mul]
    exact (congrArg _ (map_pow (w874362 w560522) _ _).symm).trans (q _ _ ((w851932.v817048 k).pow_mem fx _)
      (((a3 _ ((w851932.v817048 k).pow_mem fx _)).1 _).2 ((a3 _ fx).2.2.1 _).symm))
  have B := (tan _ p j {a | ∃ σ, v050344 (k ⊔ k₁ ⊔ E) σ ∧ w704268 (S.C D) σ y y a} Q fun a ⟨σ, f, m⟩ => (tan _ p j
    {a | w382967 Q (v950947 j a) = 0} Q fun _ => id).1 a fun i =>
      let ⟨q, v, w747348, w583709, w462446⟩ := a2 _ _ i σ inferInstance le (mul_pos (mul_pos w575353 w679522.1.pos) fl.1.pos) f
      ⟨_, A q v w747348 w583709, ((a1 σ fun z h => f z (le h)).1 a).1 m ▸ w462446⟩).2 _
    (fun Q' h => h2 _ Q' inferInstance fun σ a f m => h a ⟨σ, f, m⟩) 1
  rw [hQ, one_smul, show w514042 R _ = w514042 R (exp (ad D.L ℂ μ)) from funext (Sum.forall.2 ⟨fun i => ?_, fun i => ?_⟩), map_prod] at B
  · exact Finset.prod_ne_zero_iff.2 (fun τ _ => w459039 τ) B
  · simpa only [w514042, Sum.elim_inl, Nat.cast_smul_eq_nsmul, Matrix.exp_nsmul, w945512] using cls D _ (w447472 D.L ℂ) θ μ w343292 h1 i
  simpa only [w514042, Sum.elim_inr, Nat.cast_smul_eq_nsmul, Matrix.exp_nsmul, w460362.ex] using cls D _ w214359 θ μ w460362.lie h1 i

end w581521.w975152.K
