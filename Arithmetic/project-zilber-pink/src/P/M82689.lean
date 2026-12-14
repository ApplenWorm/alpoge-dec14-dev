import P.M33797
import P.M28074
import P.M50717

set_option autoImplicit false
noncomputable section
namespace w581521.w260135.w062698
open Matrix Module w581521.L w581521.LT.A.K w581521.w248003.B Filter
open Algebra (adjoin)
open w692049 (w793557 w277309 w962158)
open E (w870640 v734540 w722121)
open w209888 (w214344 w732326 w490593 w289900 Ext)
open w608183 (w779333 w972854)
open w248003 (w878481 w239167 w108477 w621504 w090718 v512523 w413910 w739779 w813492 w109693)
open w926680 (w871141)

theorem w573897 (w102136 : w108477) (w378702 : w621504) : ∃ c : ℕ, ∀ (k : w870640) [FiniteDimensional ℚ k] (A : Subgroup (w239167 k)) (τ : w239167 k) (r p₀ : ℕ),
    (∀ x ∈ A, τ * x * τ⁻¹ ∈ A) → 0 < r → v522024 A → w248003.w581013 r (w239167 k) → w733712 r A → ∃ (p : ℕ) (v : w793557 p), ∃ g ∈ A, w293723.w686899 v ∧ ¬ p ∣ r ∧ p ≠ p₀ ∧
      v.σ = (τ * g).1 ∧ (p : ℝ) ≤ (A.index * finrank ℚ k + Real.log r + 1 + 2) ^ c := w102136.imp fun c h k _ A τ r p₀ n w575353 ⟨k', _, o⟩ u u' => by
  have := w086941 k
  obtain ⟨p, v, a, b, b', ⟨g, d, e⟩, f⟩ := h (A.map (w239167 k).subtype) τ r {p₀} ⟨k ⊔ k', inferInstance, fun σ m =>
    ⟨⟨σ, w455086 le_sup_left m⟩, o _ (w455086 le_sup_right m), rfl⟩⟩ (by rintro _ ⟨x, m, rfl⟩; exact ⟨_, n x m, rfl⟩) w575353
    fun q O σ p n v i => ⟨⟨σ, u q O σ p n v i⟩, u' q O _ p n v i, rfl⟩
  exact ⟨p, v, g, d, a, b, Finset.notMem_singleton.1 b', (eq_inv_mul_iff_mul_eq.1 e).symm, by
    simpa [Subgroup.index_map_subtype, (w378702 k).1] using f⟩
section
variable {D : w063846} {C : D.v410370} {k : w870640} {y : w295602 D.n ℝ} {R : w878481 C k y} {σ : w239167 k} {l : ℕ} [Fact l.Prime] (i : ℚ_[l] →+* ℂ)
variable (R) in
def ev (σ : w239167 k) : ℕ := w214344 ((R.ϱ l σ).map i)
theorem w058720 (w408590 : v512523) (h : σ ∈ K R (l ^ 2)) {m : ℕ} (o : 0 < m) : ev R i (σ ^ m) = ev R i σ := by
  rw [ev, map_pow, Matrix.map_pow]
  have := w233776 (g := (R.ϱ l σ).map i) (mul_one 1) (.one_left _) ((w488808 R l σ).1.1.map i.mapMatrix) ((w408590 _).1 l i _ (w701691 h)) o
  rwa [one_mul, one_mul, sub_self, add_zero, add_zero] at this
theorem w396678 {W : w427199 D.n ℚ_[l]} {δ : w427199 D.n ℚ} {c e : ℕ} (p : W * v734540 δ ^ e = R.ϱ l σ ^ c * W) (j : ℕ) :
    SemiconjBy (W.map i) (w871141 δ ^ (e * j)) ((R.ϱ l (σ ^ (c * j))).map i) := by
  rw [← w154936 i, ← Matrix.map_pow, map_pow, pow_mul, pow_mul]; exact (SemiconjBy.pow_right p j).map i.mapMatrix
theorem w485511 {W : w427199 D.n ℚ_[l]} {δ : w427199 D.n ℚ} {c e : ℕ} (u : w490593 D.L W) (p : W * v734540 δ ^ e = R.ϱ l σ ^ c * W) (j : ℕ) :
    ev R i (σ ^ (c * j)) = w214344 (w871141 δ ^ (e * j)) := by
  have := w506057 (W := W.map i) (u.1.1.map i.mapMatrix) (.one_left _) (w396678 i p j).eq
  rwa [one_mul, one_mul, sub_self, add_zero, add_zero] at this
theorem w110838 (j : ℕ) : ‖(l : ℚ_[l])‖ ^ j = ((l : ℝ) ^ j)⁻¹ := by rw [Padic.norm_p, inv_pow]
theorem w831555 {u} (h : C.w180751 σ.1 y y u) : w977758 u (R.ϱ l σ) := fun j a b => by
  simpa [v734540, w277309] using (R.lim σ u h l).2 (l ^ j) (pow_pos (Fact.out : l.Prime).pos j) a b
variable (w553964 : w938007) (P : v921748 l)
include w553964
theorem w597919 {m} (h : ∀ τ ∈ K R (l ^ 2), ev R P.j τ ≤ m) : ∀ b ∈ v750528 C k y P, w214344 (ad D.L ℂ b) ≤ m := fun b p => by
  refine (w553964 l _ P.j).2.2 ((K R (l ^ 2)).toSubmonoid.map (R.ϱ l)) m (by rintro _ ⟨τ, q, rfl⟩; exact h τ q) (w447472 D.L ℂ b)
    (Submodule.mem_comap.1 (Submodule.span_le.2 ?_ p))
  rintro _ ⟨u, g, x, ⟨τ, t, mk⟩, a, b, rfl⟩
  obtain rfl : g = R.ϱ l ⟨τ, w183225.2 t⟩ := Matrix.ext fun r s => eq_of_norm_sub_le_zero (ge_of_tendsto'
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (Padic.norm_p_lt_one (p := l))) fun j => by
      rw [← sub_add_sub_cancel _ (u (l ^ j) r s : ℚ_[l]), w110838]
      exact (Padic.nonarchimedean _ _).trans (max_le (a j r s) ((norm_sub_rev _ _).trans_le (w831555 (σ := ⟨τ, _⟩) mk j r s))))
  refine Submodule.subset_span ⟨_, ⟨_, fun q _ => ?_, rfl⟩, _, b, (w608183.w123324.w600122 P.j x).symm⟩
  rw [map_one]
  obtain rfl | o := eq_or_ne q l
  · rw [Nat.cast_pow, norm_pow, w110838]; exact b.1
  · rw [Padic.norm_natCast_eq_one_iff.2 (((Nat.coprime_primes Fact.out Fact.out).2 o).pow_right 2), sub_eq_add_neg]
    exact w779333.add (v := w972854 q) (w488808 R q _).2.1 (w608183.w123324.w612345 w608183.w770000)
theorem w602511 (log : w209888.w938007) (h : σ ∈ K R (l ^ 2)) : ∃ m, 0 < m ∧ ∃ a ∈ v750528 C k y P, ad D.L ℂ a ∈ adjoin ℂ {(R.ϱ l (σ ^ m)).map P.j} ∧
    (R.ϱ l (σ ^ m)).map P.j ∈ adjoin ℂ {ad D.L ℂ a} := by
  obtain ⟨a, m, o, t⟩ := (log _ _ l _ ⟨_, D.mem⟩ (w488808 R l σ)).1
  obtain ⟨g1, g2, -⟩ := w553964 l (Fin D.n) P.j
  obtain ⟨A, q⟩ := g1 _ (w110838 (l := l) 2 ▸ w701691 h)
  replace q := (g2 _ _ q).2.1 m
  simp only [pow_mul] at t
  rw [tendsto_nhds_unique (g2 _ _ q).2.2 t, ← map_pow] at q
  obtain ⟨u, mk⟩ := R.ex (σ ^ m)
  refine ⟨m, o, _, Submodule.subset_span ⟨u, _, a, ⟨_, w183225.1 (σ ^ m).2, mk⟩, w831555 mk, q, rfl⟩, ?_⟩
  rw [← w608183.w123324.w600122]
  exact ⟨w437417 _ ((g2 _ _ q).1.ge (Algebra.self_mem_adjoin_singleton _ _)), w437417 _ ((g2 _ _ q).1.le (Algebra.self_mem_adjoin_singleton _ _))⟩
end
theorem small (a2 : w810138.F.w410957) {n p N N' j : ℕ} {θ : w427199 n ℚ} {Q : w427199 n ℝ} (hp : p.Prime) (q : Q.PosDef) (i : (w343542 θ)ᵀ * Q * w343542 θ = Q)
    (sep : (minpoly ℚ θ).Separable) (d : w962158 (N * p ^ j) θ) (o : 0 < N') (z : IsIntegral ℤ ((N' : ℚ) • θ)) : ∃ (b : ℕ) (s : Set ℂ), 0 < b ∧
      (b : ℝ) ≤ (2 * (N * N')) ^ n ^ 2 ∧ (∀ a ∈ s, IsAlgebraic ℚ a ∧ w581013 b a) ∧ ∀ (l : ℕ) [Fact l.Prime] (P : v921748 l) (W : w427199 n ℚ_[l]), l ≠ p →
        IsUnit W → w732326 1 W → w732326 1 W⁻¹ → ∃ (T : w427199 n ℂ) (e : Fin n → w427199 n ℂ), v593690 T ∧ CompleteOrthogonalIdempotents e ∧ (∀ χ, w853093 P.O ((b : ℂ) • e χ)) ∧
          (∀ χ i j, e χ i j ∈ Subfield.closure (Set.range P.j ∪ s)) ∧ (∀ M ∈ adjoin ℂ {T}, M ∈ Submodule.span ℂ (Set.range e)) ∧
          ∀ A ∈ adjoin ℂ {w871141 θ}, ∀ B, SemiconjBy (W.map P.j) A B → B ∈ adjoin ℂ {T} := by
  have w314287 : 0 < N * N' := mul_pos (Nat.pos_of_mul_pos_right d.1) o
  have c0 : ((N * N' : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 w314287.ne'
  obtain ⟨s, s1, s2, w624511, w886459⟩ := spec (A := ((N * N' : ℕ) : ℚ) • θ) (by rw [Nat.cast_mul, mul_smul, Nat.cast_smul_eq_nsmul]; exact z.nsmul N)
  have t0 : (((N * N' : ℕ) : ℚ) • θ).map (Rat.castHom ℂ) = ((N * N' : ℕ) : ℂ) • w871141 θ := Matrix.ext fun _ _ => by simp [w871141]
  rw [t0] at s2
  have dg : v593690 (((N * N' : ℕ) : ℂ) • w871141 θ) := (w210344 ((sep.map (f := Rat.castHom ℂ)).of_dvd (minpoly.dvd ℂ (w871141 θ)
    ((w149089 (Rat.castHom ℂ) θ _).symm.trans (by rw [minpoly.aeval]; simp))))).v376620 (Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton _ _) _)
  obtain ⟨b, w277002, w747348, w583709⟩ := w739387 (Q := N * N') (fun _ => LT.A.w223935 a2) w624511 (by exact_mod_cast w314287) (fun a m => ⟨w886459 a m, by
    obtain ⟨v, o, e⟩ := w309092.1 ((s2 a).1 m)
    have := v939934 q i (μ := ((N * N' : ℕ) : ℂ)⁻¹ * a) o (by
      rw [mul_smul, ← e, smul_mulVec, inv_smul_smul₀ c0]
      exact congrArg (· *ᵥ v) (Matrix.ext fun _ _ => Complex.ofReal_ratCast _))
    rw [norm_mul, norm_inv, inv_mul_eq_one₀ (norm_ne_zero_iff.2 c0)] at this
    simp [← this]⟩) s1
  refine ⟨b, s, w277002, w747348, fun a m => ⟨(w886459 a m).tower_top.isAlgebraic, fun r O σ r1 r2 w080042 w773159 => (w583709 a m).elim fun c h =>
    w420516 w886459 m (w624511 σ a m) h.1 h.2 O r1 r2 w080042 (w773159 a (w213143 O (w886459 a m)) (w886459 a m).tower_top.isAlgebraic)⟩, fun l _ P W lp u w w' => ?_⟩
  have sc : SemiconjBy (W.map P.j) (((N * N' : ℕ) : ℂ) • w871141 θ) ((W * v734540 (((N * N' : ℕ) : ℚ) • θ) * W⁻¹).map P.j) := by
    rw [← t0, SemiconjBy, ← Matrix.map_mul, nonsing_inv_mul_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 u), Matrix.map_mul, w154936]
    rfl
  have w791763 : w732326 1 (W * v734540 (((N * N' : ℕ) : ℚ) • θ) * W⁻¹) := by
    obtain ⟨A, -, e, -⟩ := d.2.2
    have p0 : (p : ℚ) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero)
    have : ((N * N' : ℕ) : ℚ) • θ = ((N' : ℚ) / p ^ j) • w277309 A := by
      rw [e, smul_smul]; congr 1; push_cast; field_simp
    rw [this]
    exact w608183.w123324.w867180 ((w779333.mul (v := w972854 l) w (w608183.w123324.w867180 (w608183.w123324.w818450 (l := l) ((N' : ℚ) / p ^ j) A) (s := 1) (by
      push_cast
      rw [norm_div, norm_pow, Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes Fact.out hp).2 lp), one_pow, div_one]
      exact IsUltrametricDist.norm_natCast_le_one _ _)) one_pos.le one_pos.le).mul w' (by positivity) one_pos.le) (by simp)
  generalize W * v734540 (((N * N' : ℕ) : ℚ) • θ) * W⁻¹ = T at sc w791763
  replace u : IsUnit (W.map P.j) := u.map P.j.mapMatrix
  have cr : ∀ f : Polynomial ℂ, (∀ a ∈ s, f.eval a = 0) → Polynomial.aeval (T.map P.j) f = 0 := fun f h => u.mul_left_eq_zero.1 (by
    rw [← (w849978 sc f).eq, dg.ext (M := Polynomial.aeval _ f) (N := 0) fun μ v e => ?_, mul_zero]
    obtain rfl | o := eq_or_ne v 0
    · rw [mulVec_zero, mulVec_zero]
    · exact (w468006 _ f μ v e).trans (by simp [h μ ((s2 μ).2 (w309092.2 ⟨v, o, e⟩))]))
  obtain ⟨e, e1, e2, w694113⟩ := proj _ cr s1
  refine ⟨_, e, w210344 (w080611 (t := s) Function.injective_id (cr _ fun a m => by
    rw [Polynomial.eval_prod]; exact Finset.prod_eq_zero m (by simp))), e1, w694113 P.O.toSubring b (fun a m => ⟨w213143 _ (w886459 a m),
      (w583709 a m).imp fun _ h => ⟨w213143 _ h.1, h.2⟩⟩) fun r t => (P.int _).2 (w791763 r t), fun χ => one_smul ℂ (e χ) ▸ w694113 (Subfield.closure _).toSubring 1
      (fun a m => ⟨Subfield.subset_closure (.inr m), _, Subfield.inv_mem _ (prod_mem fun x k => sub_mem (Subfield.subset_closure (.inr m))
        (Subfield.subset_closure (.inr (Finset.mem_of_mem_erase k)))), (inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 fun x k =>
          sub_ne_zero.2 (Finset.ne_of_mem_erase k).symm)).symm⟩) (fun r t => Subfield.subset_closure (.inl ⟨_, rfl⟩)) χ, e2, fun A m B h => ?_⟩
  replace m := w547646 (inv_smul_smul₀ c0 (w871141 θ) ▸ Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton ℂ (((N * N' : ℕ) : ℂ) • w871141 θ)) _) m
  rw [Algebra.adjoin_singleton_eq_range_aeval] at m ⊢
  obtain ⟨f, rfl⟩ := m
  exact ⟨f, u.mul_right_cancel ((w849978 sc f).eq.symm.trans h.eq)⟩
variable {S : w911996} (w269440 : w090718) (ne : w289900) (w408590 : v512523)
include w269440 ne w408590
theorem w586911 (D : w063846) (l : ℕ) [Fact l.Prime] : ∃ c : ℕ, ∀ {C : D.v410370} {k y} (R : w878481 C k y) (i : ℚ_[l] →+* ℂ) (G : Subgroup (w239167 k)),
    G ≤ K R (l ^ 2) → G.index ≠ 0 → ∃ g₁ ∈ G, ∃ N ≤ G, ∃ j, (∀ x ∈ N, g₁ * x * g₁⁻¹ ∈ N) ∧ N.index ≤ c * G.index ∧ G ⊓ K R (l ^ j) ≤ N ∧
      ∀ g ∈ N, ∀ τ ∈ K R (l ^ 2), ev R i τ ≤ ev R i (g₁ * g) := by
  obtain ⟨d, q⟩ := w367289 (n := D.n) ne 1
  simp only [one_mul, sub_self, add_zero] at q
  refine (w269440 (Fin D.n) l d 1).imp fun c h C k y R i G p w899098 => ?_
  obtain ⟨τ, u, v⟩ := w767022 (S := K R (l ^ 2)) (ev R i) (fun _ => w277590 _) ⟨1, one_mem _⟩
  obtain ⟨m, o, -, w⟩ := Subgroup.exists_pow_mem_of_index_ne_zero w899098 τ
  obtain ⟨Q, w087246, w105579, w358612⟩ := q ((R.ϱ l (τ ^ m)).map i)
  obtain ⟨g₁, -, N, e, a2, -, -, w531508, e0, w142267, a7⟩ := h G ((R.ϱ l).comp G.subtype) i (fun _ => Q) ⊤ 1 (fun g => w701691 (p g.2)) inferInstance
    (by simp) fun _ => ⟨w087246, ⟨_, w⟩, w105579⟩
  obtain ⟨j, z⟩ := exists_pow_lt_of_lt_one e0 (Padic.norm_p_lt_one (p := l))
  refine ⟨g₁, g₁.2, N.map G.subtype, Subgroup.map_subtype_le N, j, ?_, ?_,
    fun x b => ⟨⟨x, b.1⟩, w142267 _ trivial fun u v => (w701691 b.2 u v).trans_lt z, rfl⟩, ?_⟩
  · rintro _ ⟨x, b, rfl⟩; exact ⟨_, a2.1 x b g₁, rfl⟩
  · rw [Subgroup.index_map_subtype]
    exact Nat.mul_le_mul_right _ (Subgroup.relIndex_top_right N ▸ w531508)
  · rintro _ ⟨x, b, rfl⟩ τ' t
    exact ((v τ' t).trans (w058720 i w408590 u o).ge).trans (w358612 ((R.ϱ l (g₁ * x)).map i) (one_mul g₁ ▸ a7 x b 0))
variable (w102136 : w722121 → w108477) (w378702 : w621504) (w665164 : w413910) (x : Ext S)
include w102136 w378702 w665164 x
theorem w466935 {D U₀ y k η m} (s : Top.w488272 D U₀) (hy : y ∈ w398963 U₀) (R : w878481 (S.C D) k y) (i : ℚ_[3] →+* ℂ) (hi : (S.C D).w231743 k y)
    (hh : (S.C D).v489348 k y η) (top : ∀ τ ∈ K R (3 ^ 2), ev R i τ ≤ m) (l : ℕ) [Fact l.Prime] (κ : ℚ_[l] →+* ℂ) :
    ∀ τ ∈ K R (l ^ 2), ev R κ τ ≤ m := fun τ hτ => by
  obtain ⟨r₀, _, r2, w641148⟩ := x.w265582.1 D U₀ s
  obtain ⟨c, c', ζ, c0, az, w265582⟩ := x.w265582.2.1 D (w909258 s) r₀ r2
  obtain ⟨_, w113447⟩ := x.ar.2.2.2.1 D
  obtain ⟨r, w575353, -, w113447⟩ := w113447 y k η hi hh
  obtain ⟨_, st⟩ := w586911 w269440 ne w408590 D l
  obtain ⟨_, pl⟩ := v485645 (w102136 x.ar.2.1) w378702
  have := hi.2.1
  have w702372 := (Fact.out : l.Prime).pos
  have o : v522024 (K R (l ^ 2 * (3 ^ 2 * r₀)) ⊓ (w239167 (IntermediateField.adjoin ℚ {ζ})).subgroupOf (w239167 k)) := (w642305 R (by positivity)).v467638
    ⟨_, IntermediateField.adjoin.finiteDimensional az.isIntegral, fun _ a => a⟩
  obtain ⟨g₁, a1, N, a2, j, a3, -, w560602, w531508⟩ := st R κ _ (inf_le_left.trans (w755441 (dvd_mul_right _ _))) (o.v498322 w378702)
  obtain ⟨k', _, o'⟩ := (o.v467638 (w642305 R (pow_pos w702372 j))).mono w560602
  obtain ⟨r', r1, u⟩ := w088592 w378702 (k ⊔ k')
  replace u := w435785 u (dvd_mul_right r' (r * (c' + l + 3).factorial))
  obtain ⟨p, w, g, w747348, w583709, w462446, w810668, -⟩ := pl k N g₁ _ a3 (by positivity) ⟨k', inferInstance, o'⟩
    (fun q O σ a b c d => w455086 le_sup_left (u q O σ a b c d)) fun q O σ a b c d => o' σ (w455086 le_sup_right (u q O σ a b c d))
  have w042049 := w090264 w w462446 ((dvd_mul_left _ _).mul_left _)
  obtain ⟨m1, w066881⟩ := mul_mem a1 (a2 w747348)
  obtain ⟨γ, mk⟩ := R.ex (g₁ * g)
  obtain ⟨E, f, z, ω, 𝔱, δ₀, δ, w265582, -⟩ := w265582 p w y γ w583709 (w641148 y hi.1 hy) ((w494461 (by omega) mk).1 (w755441 ((dvd_mul_left _ _).mul_left _) m1))
    (by omega) (w810668 ▸ w183225.1 w066881 _ (IntermediateField.mem_adjoin_simple_self ℚ ζ))
    (w113447 p w (mt (fun d => (d.mul_right _).mul_left _) w462446) (w810668 ▸ w183225.1 (g₁ * g).2)) (w810668 ▸ mk)
  have t := w665164 D _ k y R _ p w r₀ γ c E f z ω 𝔱 δ₀ δ (by omega) mk w265582
  obtain ⟨W, -, w247127, -, w850106, -⟩ := t l (by omega)
  obtain ⟨W', -, w392929, -, w231367, -⟩ := t 3 (by omega)
  refine (w531508 g w747348 τ hτ).trans ?_
  rw [← w058720 κ w408590 (w755441 (dvd_mul_right _ _) m1) (mul_pos (mul_pos c0 w265582.frob.1) one_pos), w485511 _ w247127 w850106, ← w485511 i w392929 w231367]
  exact top _ (pow_mem (w755441 (R := R) ((dvd_mul_right _ _).mul_left _) m1) _)
omit w269440 ne w408590 w102136 w378702 w665164 x in
theorem w232604 (I K a b b' c c' n : ℕ) : ∃ e : ℕ, ∀ X J d s t t' u p N N' B : ℝ, 2 ≤ X → 0 ≤ J → 0 ≤ d → 0 ≤ s + (t + (t' + u)) → 0 ≤ p →
    0 ≤ N → 0 ≤ N' → 0 ≤ B → J ≤ I → d ≤ X ^ 1 → s ≤ X ^ a → t ≤ X ^ b → t' ≤ X ^ b' → u ≤ K → p ≤ (J * d + (s + (t + (t' + u))) + 1 + 2) ^ c →
    N ≤ p ^ c' → N' ≤ p ^ c' → B ≤ (2 * (N * N')) ^ n → p * B ≤ X ^ e :=
  ⟨_, fun X _ _ _ _ _ _ _ _ _ _ x _ _ _ _ _ _ _ J d s t t' u p N N' B =>
    have x' := x.trans_eq (pow_one X).symm
    have p := p.trans (w541109 (w407332 x (w407332 x (w407332 x (w380233 x (J.trans (w693794 x I)) d) (w407332 x s (w407332 x t (w407332 x t' (u.trans (w693794 x K))))))
      (one_le_two.trans x')) x') c)
    w380233 x p (B.trans (w541109 (w380233 x x' (w380233 x (N.trans (w541109 p c')) (N'.trans (w541109 p c')))) n))⟩
theorem tor (a2 : w810138.F.w410957) (log : w209888.w938007) (w929797 : w813492) (w319400 : w739779) (mk : w109693) (w553964 : w938007) (w031609 : w435401) (w592866 : w240711) (w509020 : w086137 S)
    (gen : w802107 S) : w804198 S := fun D U₀ s => by
  obtain ⟨r₀, _, r2, w641148⟩ := x.w265582.1 D U₀ s
  obtain ⟨c, c', ζ, c0, az, w265582⟩ := x.w265582.2.1 D (w909258 s) r₀ r2
  obtain ⟨c₀, m768693⟩ := x.ar.2.2.1 D
  obtain ⟨c₁, w113447⟩ := x.ar.2.2.2.1 D
  obtain ⟨_, id⟩ := w319400 D
  obtain ⟨_, w592866⟩ := w592866 D
  obtain ⟨a, st⟩ := w586911 w269440 ne w408590 D 3
  obtain ⟨b, w517237⟩ := w444202 x.w265582.2.2.2.2.2 (w909258 s)
  obtain ⟨cp, pl⟩ := w573897 (w102136 x.ar.2.1) w378702
  obtain ⟨i⟩ := (w031609 3).1
  have w622489 := IntermediateField.mem_adjoin_simple_self ℚ ζ
  have := IntermediateField.adjoin.finiteDimensional az.isIntegral
  generalize IntermediateField.adjoin ℚ {ζ} = F at *
  have := w086941 F
  obtain ⟨r', r1, u'⟩ := w088592 w378702 F
  have M0 : 0 < 3 ^ 2 * r₀ := by positivity
  refine (w232604 (a * ((3 ^ 2 * r₀) ^ D.n ^ 2 * finrank ℚ F)) (r' * (c' + 3).factorial) c₀ (3 ^ 2 * r₀ * b) (3 ^ 2 * r₀ * c₁) cp c'
    (D.n ^ 2)).imp fun e h y hy k η hi' hh' p₀ => ?_
  obtain ⟨k₀, _, w219224, hi, hh, w614456⟩ := m768693 y k η hi' hh'
  obtain ⟨R⟩ := mk D _ k₀ y hi
  have := hi'.2.1
  have w512593 := hh'.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := by positivity
  have d1 : (finrank ℚ k₀ : ℝ) ≤ finrank ℚ k := by exact_mod_cast Submodule.finrank_mono (s := k₀.toSubmodule) (t := k.toSubmodule) w219224
  generalize hX : finrank ℚ k + η + 2 = X at w614456 ⊢
  have w838305 : 2 ≤ X := by linarith
  have w862646 : finrank ℚ k₀ + finrank ℚ k * η + 2 ≤ X ^ (3 ^ 2 * r₀) :=
    le_trans (by rw [← hX]; nlinarith [mul_nonneg d0 w512593]) (pow_le_pow_right₀ (by linarith) (by omega : 2 ≤ _))
  obtain ⟨t, t0, t1, t2⟩ := w517237 R _ _ hi hh M0 w862646 ((w693794 w838305 _).trans (le_self_pow₀ (one_le_pow₀ (by linarith)) four_ne_zero))
  obtain ⟨r, w575353, w080042, w113447⟩ := w113447 y k₀ _ hi hh
  have o : v522024 (K R (3 ^ 2 * r₀) ⊓ (w239167 F).subgroupOf (w239167 k₀)) := (w642305 R M0).v467638 ⟨F, inferInstance, fun _ a => a⟩
  obtain ⟨g₁, a1, N, a2', j, a3, w560602, w531508, w142267⟩ := st R i.j _ (inf_le_left.trans (w755441 (dvd_mul_right _ _))) (o.v498322 w378702)
  have w450000 := Int.natAbs_pos.2 (NumberField.discr_ne_zero k₀)
  obtain ⟨p, w, g, w747348, w583709, w462446, w623347, w810668, w355749⟩ := pl k₀ N g₁ ((NumberField.discr k₀).natAbs * (t * (r * (r' * (c' + 3).factorial)))) p₀ a3
    (by positivity) ((o.v467638 (w642305 R (pow_pos three_pos j))).mono w531508) (w435785 (w378702 k₀).2 (dvd_mul_right _ _)) fun q O σ a b c d =>
      have := t2 (j + 1) q O σ a (mt (fun f => (f.mul_right _).mul_left _) b) c d
      w531508 ⟨⟨w755441 (dvd_pow_self _ j.succ_ne_zero) this, u' q O σ a (mt (fun f => (((f.mul_right _).mul_left _).mul_left _).mul_left _) b) c d⟩,
        w755441 (pow_dvd_pow_of_dvd_of_le ((dvd_pow_self 3 two_ne_zero).mul_right r₀) j.le_succ) this⟩
  have w042049 := w090264 w w462446 ((((dvd_mul_left _ _).mul_left _).mul_left _).mul_left _)
  obtain ⟨m1, w066881⟩ := mul_mem a1 (a2' w747348)
  replace w142267 := w142267 g w747348
  generalize g₁ * g = σ at *
  obtain ⟨γ, mk⟩ := R.ex σ
  obtain ⟨E, f, z, ω, 𝔱, δ₀, δ, w265582, -, ce, -⟩ := w265582 p w y γ w583709 (w641148 y hi.1 hy) ((w494461 (by omega) mk).1 (w755441 (dvd_mul_left _ _) m1))
    (by omega) (w810668 ▸ w183225.1 w066881 _ w622489) (w113447 p w (mt (fun d => ((d.mul_right _).mul_left _).mul_left _) w462446) (w810668 ▸ w183225.1 σ.2)) (w810668 ▸ mk)
  obtain ⟨θ, e1, e2, w694113, ⟨n, n1, j', w570428⟩, n', w074350, w809400, w888237⟩ := ce x.ar.1
  obtain ⟨w085608, -, g1, g2, ⟨_, -, w731638⟩, -⟩ := w265582.frob
  have w001209 : w343542 δ *ᵥ z = z := w934931 (W := (w343542 δ).mulVecLin.eqLocus .id).2 (fun a h => (w506176 δ a).trans (congrArg w729349 (g2 a h))) w265582.tor.1.2.2
  have cm : Commute (ad D.L ℝ z) (w343542 θ) := Algebra.commute_of_mem_adjoin_singleton_of_commute
    (w437417 (Rat.castHom ℝ) e1) ((w608183.w123324.w883293 (Rat.castHom ℝ) g1.1 z).trans (congrArg (ad D.L ℝ · * _) w001209)).symm
  obtain ⟨sep, -⟩ := id z w265582.tor.1.1 θ n n' (p ^ j') w694113.1 cm.eq.symm
    (fun ω h => (Algebra.commute_of_mem_adjoin_singleton_of_commute e1 ((w929797 D).1 𝔱 δ (Submodule.ext fun b =>
      w860166.trans (w265582.tor.2.1 b).symm) ⟨(isUnit_iff_isUnit_det _).2 w731638.2.1.isUnit, g1.1⟩ g2 ω h).symm).eq.symm) w570428 w809400 w888237
  obtain ⟨β, 𝒮, w564077, w704652, w113818, w553221⟩ := small a2 w.hp.1 (w915505 w265582.tor.1.1).2 (by
    rw [mul_neg, neg_mul, ← mul_assoc, mul_assoc _ _ (w343542 θ), ((Commute.one_left _).add_left ((cm.pow_left 2).smul_left 2)).eq, ← mul_assoc]
    exact congrArg (-(· * _)) ((w608183.w123324.w883293 (Rat.castHom ℝ) w694113.1).w825663 (mul_nonsing_inv _
      ((Rat.castHom ℝ).map_det θ ▸ w570428.2.1.isUnit.map _)))) sep w570428 w809400 w888237
  refine ⟨p, β, 𝒮, w.hp.1, w623347, w564077, ?_, w113818, fun l _ P lp => ?_⟩
  · rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)] at w355749
    refine h X _ _ _ _ _ _ _ _ _ _ w838305 (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
      (by positivity) ?_ (by linarith) (by rwa [Nat.cast_natAbs, Int.cast_abs]) (pow_mul X _ b ▸ t1) (w080042.trans (w541109 w862646 c₁))
      (Real.log_le_self (by positivity)) w355749 (by exact_mod_cast n1) (by exact_mod_cast w074350) w704652
    exact_mod_cast w560602.trans (Nat.mul_le_mul_left _ (Subgroup.index_inf_le.trans (Nat.mul_le_mul (w957964 R M0).2 (by
      have := (Subgroup.relIndex_top_right _).trans (w378702 F).1
      exact this ▸ Subgroup.relIndex_le_of_le_right le_top (this ▸ finrank_pos.ne')))))
  have t := w665164 D _ k₀ y R _ p w r₀ γ c E f z ω 𝔱 δ₀ δ (by omega) mk w265582
  obtain ⟨W, -, w247127, -, w850106, -⟩ := t l lp
  obtain ⟨W', -, w392929, -, w231367, -⟩ := t 3 (by omega)
  obtain ⟨T, ε, v1, v2, v3, w490815, w269817, v6⟩ := w553221 l P W lp w247127.1.1 w247127.2.1 w247127.2.2
  obtain ⟨m, o, -, h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (w957964 R (pow_pos (Fact.out : l.Prime).pos 2)).1 (σ ^ (c * f))
  obtain ⟨m', o', A, w087246, w105579, w358612⟩ := w602511 w553964 P log h
  rw [← pow_mul, ← pow_mul] at w105579 w358612
  replace w105579 := w547646 (v6 _ (pow_mem (w437417 (Rat.castHom ℂ) e2) _) _ (w396678 P.j w850106 (m * m'))) w105579
  have w382937 := w597919 w553964 P (w466935 w269440 ne w408590 w102136 w378702 w665164 x s hy R i.j hi hh w142267 l P.j)
  rw [← w058720 i.j w408590 (w755441 (dvd_mul_right _ _) m1) (mul_pos (mul_pos c0 w085608) (mul_pos o o')), w485511 _ w392929 w231367, ← w485511 P.j w247127 w850106] at w382937
  rw [← (w509020 D y k₀ l P hi).2.2 k w219224 inferInstance] at w087246 w382937
  obtain ⟨⟨𝔢, U, de⟩, s1, s2, -⟩ := w592866 y hi.1
  obtain ⟨hu, w582664, -⟩ := w509020 D y k l P hi'
  obtain ⟨w456038, w475049, -⟩ := gen D y k l P hi' U 𝔢 de
  obtain ⟨w123008, w617143, w020316, w209388⟩ := w194421 hu w582664 rfl w456038 w475049 s1 s2 w087246 (v1.v376620 w105579) fun b q => (w382937 b q).trans (w655443 w358612)
  exact ⟨ε, ⟨v2, v3, w123008, w617143, w020316, fun s q => w269817 _ (w547646 w105579 (w209388 s q))⟩, w490815⟩
theorem w211829 (a2 : w810138.F.w410957) (log : w209888.w938007) (w929797 : w813492) (w319400 : w739779) (mk : w109693) (w : w006683) (r : w525142) (fx : w693383) (w553964 : w938007) (pr : w834153)
    (lc : w001338) (pl : w435401) (w592866 : w240711) (re : w310641) (sp : w350496) (w510753 : w183055) (w753228 : w234091.w706953) (w391106 : w573373) (w338389 : w365847) (t1 : w700457) (en : Top.w009005)
    (s0 : w234091.w833556) (w575353 : w065527 S) (rk : w209888.w275183 S) (w410163 : E.w621591 S) (a : w880438 S) (b : w023149 S) (g : w028999 S) (f : w232696 S) (c : w190504 S)
    (l : w563841 S) (e : w860021 S) : Top.w415423 S :=
  have a := a w pr w510753 w753228
  have b := b w553964 w391106 w338389 t1 w753228 en w575353
  have g := g w r fx w553964 pl w592866 re sp w510753 s0 x.w265582.2.2.2.1 rk a b
  have t := tor w269440 ne w408590 w102136 w378702 w665164 x a2 log w929797 w319400 mk w553964 pl w592866 b g
  e w592866 w410163 (c pl w592866 t) (l pl w592866 re sp lc w753228 w410163 a g t (f w pl g t))

end w581521.w260135.w062698
