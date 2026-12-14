import P.M54230
import P.M59891
import P.M72960

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace w581521.w240050.w400646
open Matrix Complex Filter Topology w581521.w964983.P w581521.w240050.Ab
open w964983 (v930430)
open w810138 (w478944)
open v783488.w851393 (w206181)
open MvPolynomial (eval)
variable {D : w063846} {K : w151962 D} (cn : w964983.w731612) (w040329 : w650551) (w648164 : w410158) (it : w291498) (w537118 : w964983.w388141) {k M N : ℕ} {f g f' g' : w585939 D}
  {y : w295602 D.n ℝ} {β γ δ : w473129 D.n} {c : w773707 D}

theorem w912113 (d : M ∣ N) : D.w499190 N ≤ D.w499190 M := by
  exact Subgroup.closure_mono fun _ h => ⟨h.1, fun i j => (Int.natCast_dvd_natCast.2 d).trans (h.2 i j)⟩
theorem w889667 : v522024 D D.X := by
  exact fun _ h => ⟨h, self_mem_nhdsWithin⟩
theorem w536385 : v276258 D (w343542 (w430843 γ)) k f = w964983.v276258 D γ k f := by
  rw [K.w081364, show w343542 (w430843 γ) = L.w656176 ℝ γ from Matrix.ext fun _ _ => Rat.cast_intCast _]
theorem w460362 (w899098 : v568754.w950072) (D : w063846) (h : 0 < N) : ∃ Δ : Set (w473129 D.n), Δ.Finite ∧ Δ ⊆ D.w499190 3 ∧
    ∀ γ ∈ D.w499190 3, ∃ δ ∈ Δ, γ * δ⁻¹ ∈ D.w499190 N := by
  exact K.v302180 fun z => ((w899098 D).1 N h).2.index_ne_zero (Subgroup.relIndex_eq_zero_of_le_right (w912113 (one_dvd 3)) z)
theorem w967966 (h : 0 < N) : Finite {M // 3 ∣ M ∧ M ∣ N} := by
  exact ((Set.finite_Iic N).subset (t := {M | 3 ∣ M ∧ M ∣ N}) fun _ m => Nat.le_of_dvd h m.2).to_subtype

section
include cn
theorem w359074 (m : D.w387038 M k f) (h : γ ∈ D.w499190 M) (hy : y ∈ D.X) : w964983.v276258 D γ k f y = f y := by
  exact (congrArg (· / _) (m.2 γ h y hy)).trans (mul_div_cancel_left₀ _ (pow_ne_zero k (w733844 cn (w206181 h) hy).1))
theorem w007183 (m : D.w387038 M k f) (h : δ ∈ D.w499190 3) (e : γ * δ⁻¹ ∈ D.w499190 M) (hy : y ∈ D.X) :
    w964983.v276258 D δ k f y = w964983.v276258 D γ k f y := by
  rw [← inv_mul_cancel_right γ δ, ← w681958 cn h hy]
  exact congrArg (· / _) (w359074 cn m e (w893910 (w206181 h) hy)).symm
include w537118 in
theorem v857391 (w899098 : v568754.w950072) (h0 : 0 < M) (m : D.w387038 M k f) (h : β ∈ D.w499190 3) : w879198 D k (w964983.v276258 D β k f) ∧ w879198 D k f := by
  obtain ⟨Δ, a, b, e⟩ := w460362 w899098 D h0
  have : (fun γ (y : D.X) => w964983.v276258 D γ k f y) '' D.w499190 3 ⊆ (fun γ (y : D.X) => w964983.v276258 D γ k f y) '' Δ := by
    rintro _ ⟨γ, p, rfl⟩
    exact (e γ p).imp fun δ q => ⟨q.1, funext fun y => w007183 cn m (b q.1) q.2 y.2⟩
  refine ⟨⟨((w537118 D).2.2 β k f (w206181 h)).1 m.1, ((a.image _).subset this).subset ?_⟩, m.1, (a.image _).subset this⟩
  rintro _ ⟨γ, p, rfl⟩
  exact ⟨β * γ, mul_mem h p, funext fun y => (w681958 cn p y.2).symm⟩
theorem w860286 (d : 3 ∣ M) {S : Set (w473129 D.n)} (s : D.w499190 M ≤ Subgroup.closure (S ∩ D.w499190 M)) (m : f ∈ D.w414667)
    (h : ∀ γ ∈ S, γ ∈ D.w499190 M → ∀ y ∈ D.X, w964983.v276258 D γ k f y = f y) : D.w387038 M k f := by
  have : ∀ γ ∈ Subgroup.closure (S ∩ D.w499190 M), γ ∈ D.w499190 3 ∧ ∀ y ∈ D.X, w964983.v276258 D γ k f y = f y := fun γ p => by
    induction p using Subgroup.closure_induction with
    | mem γ p => exact ⟨w912113 d p.2, h γ p.1 p.2⟩
    | one => exact ⟨one_mem _, fun y hy => by
        rw [w964983.v276258, v834731, show v930430 D 1 = 1 from L.w533388, w827375 cn hy, one_pow, div_one]⟩
    | mul γ δ _ _ a b => exact ⟨mul_mem a.1 b.1, fun y hy => (w681958 cn b.1 hy).symm.trans
        ((congrArg (· / _) (a.2 _ (w893910 (w206181 b.1) hy))).trans (b.2 y hy))⟩
    | inv γ _ a => exact ⟨inv_mem a.1, fun y hy => (congrArg (· / _) (a.2 _ (w893910 (w206181 (inv_mem a.1)) hy)).symm).trans
        (w868073 cn a.1 hy)⟩
  exact ⟨m, fun γ p y hy => ((div_eq_iff (pow_ne_zero k (w733844 cn (w206181 p) hy).1)).1 ((this γ (s p)).2 y hy)).trans
    (mul_comm _ _)⟩
end

include w648164
theorem w317114 (h : K.J c k f f') (a : ∀ x ∈ D.X, f x = g x) (b : ∀ x ∈ D.X, f' x = g' x) : K.J c k g g' := by
  exact (w399097 K w648164 ((((w648164 D K c).2.2.2.1 _ _ _ h).2.2.2.1 g').2 (eventually_mem_nhdsWithin.mono b))).2
    (eventually_mem_nhdsWithin.mono a)
theorem w713768 (h : K.J c k f f') (a : ℂ) : K.J c k (a • f) (c.σ a • f') := by
  have := (((w648164 D K c).2.2.2.1 _ _ _ h).2.2.2.2 _ _ _ (a - 1) h).2 rfl
  rwa [map_sub, map_one, sub_smul, sub_smul, one_smul, one_smul, sub_add_cancel, sub_add_cancel] at this
theorem w746218 {κ : Type} {θ θ' : w295602 D.n ℝ → κ → ℂ} (h : K.w031389 c k θ θ') : w478944 (θ' c.y') (c.σ ∘ θ c.y) := by
  exact ⟨_, pow_ne_zero k c.ok.2.2.2.1, funext fun i => ((w648164 D K c).2.2.2.1 _ _ _ (h i)).2.2.1⟩
include it in
theorem w001567 {r j : ℕ} {θ θ' : w295602 D.n ℝ → Fin r → ℂ} (B : w053045 M k θ) (h : K.w031389 c k θ θ') {P : MvPolynomial (Fin r) ℂ}
    (p : P.IsHomogeneous j) (z : ∀ x ∈ D.X, eval (θ' x) (P.map (c.σ : ℂ →+* ℂ)) = 0) : ∀ x ∈ D.X, eval (θ x) P = 0 := by
  obtain ⟨⟨_, B, -⟩, -⟩ := B
  obtain ⟨_, -, u⟩ := B.full
  have a := (w648164 D K c).2.2.2.2.1 _ _ _ _ _ P h p
  exact (it D _).2.2 0 _ w889667 isPreconnected_connectedComponentIn (fun x m => ⟨(it D _).1.1 ((u j _).2
    ⟨P, p, fun _ _ => rfl⟩).1.1 x m, 0, analyticAt_const, .of_forall fun _ => rfl⟩) _ c.ok.1 ((w399097 K w648164 a).1
      (w317114 w648164 (w713768 w648164 a 0) (fun _ _ => zero_mul _) fun x m => by simp [z x m]))
include cn it in
theorem w443571 {r : ℕ} {η : w295602 D.n ℝ → Fin r → ℂ} (d : 3 ∣ M) (B : w053045 M k η) (R : w359927 η) {S : Set (w473129 D.n)}
    (s : D.w499190 M ≤ Subgroup.closure (S ∩ D.w499190 M)) : ∃ Q : Set (w295602 D.n ℝ), Q.Finite ∧ (∀ q ∈ Q, D.w296332 q) ∧
    ∀ (σ : ℂ ≃+* ℂ) (η' : w295602 D.n ℝ → Fin r → ℂ), (∀ i, (η' · i) ∈ D.w414667) → (∀ x ∈ D.X,
      (∃ c : w773707 D, c.σ = σ ∧ c.y' = x ∧ (x ∈ Q → c.y = x) ∧ K.w031389 c k η η') ∧ ∃ c : w773707 D, c.y' = x ∧ K.w031389 c k η η' ∧
        ∀ γ ∈ S, ∀ i, K.J c k (w964983.v276258 D γ k (η · i)) (w964983.v276258 D γ k (η' · i))) → ∃ t : ℂ, t ≠ 0 ∧ ∀ x ∈ D.X, η' x = t • η x := by
  obtain ⟨Q, w087246, w105579, R⟩ := R
  refine ⟨Q, w087246, w105579, fun σ η' m h => ?_⟩
  choose A hA using fun i => show ∃ a : Fin r → ℂ, ∀ x ∈ D.X, η' x i = a ⬝ᵥ η x by
    obtain ⟨P, p, e⟩ := B.2.2.2.2 1 (η' · i) ((mul_one k).symm ▸ w860286 cn d s (m i) fun γ a b x hx => by
      obtain ⟨c, rfl, u, v⟩ := (h x hx).2
      exact (((((w648164 D K c).2.2.2.1 _ _ _ (u i)).2.2.2.1 _).1 (w317114 w648164 (v γ a i) (fun _ => w359074 cn (B.2.2.1 i) b)
        fun _ _ => rfl)).eq_of_nhdsWithin hx).symm)
    rw [← MvPolynomial.mem_homogeneousSubmodule, MvPolynomial.homogeneousSubmodule_one_eq_span_X,
      Submodule.mem_span_range_iff_exists_fun] at p
    obtain ⟨a, rfl⟩ := p
    exact ⟨a, fun x hx => (e x hx).trans (by simp [dotProduct])⟩
  have e : ∀ x ∈ D.X, of A *ᵥ η x = η' x := fun x hx => funext fun i => (hA i x hx).symm
  obtain ⟨t, t0, ht⟩ := R σ (of A) (fun x hx => by
    obtain ⟨c, rfl, rfl, u, v⟩ := (h x hx).1
    exact ⟨c.y, c.ok.1, (e _ hx).symm ▸ w746218 w648164 v, u⟩) fun j P p => ⟨fun z x hx => by
      obtain ⟨c, rfl, rfl, -, v⟩ := (h x hx).1
      have := ((w648164 D K c).2.2.2.1 _ _ _ ((w648164 D K c).2.2.2.2.1 _ _ _ _ _ P v p)).2.2.1
      simp only [z _ c.ok.1, map_zero] at this
      rw [e _ hx]
      exact (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ c.ok.2.2.2.1), fun z => by
      obtain ⟨c, rfl, -, -, v⟩ := (h _ w350410).1
      exact w001567 w648164 it B v p fun x hx => e x hx ▸ z x hx⟩
  exact ⟨t, t0, fun x hx => by rw [← e x hx, ht, smul_mulVec, one_mulVec]⟩

include cn it w537118 in
theorem w382577 (w899098 : v568754.w950072) (fg : v715206) (el : w159209) (ex : w944014) : w572879 := by
  intro D K Y N h0
  have h3 : 0 < 3 * N := by positivity
  obtain ⟨Δ, d1, d2, d3⟩ := w460362 w899098 D h3
  obtain ⟨S, s1, s2⟩ := (Subgroup.fg_iff _).1 (fg D _ h3)
  have w624511 : S ⊆ D.w499190 (3 * N) := s1 ▸ Subgroup.subset_closure
  have := w967966 h3
  let ι := {M // 3 ∣ M ∧ M ∣ 3 * N}
  have := Fintype.ofFinite ι
  have b := fun M : ι => Y.bs M (Nat.pos_of_dvd_of_pos M.2.2 h3) M.2.1
  choose j hj using fun M => (b M).1
  choose Q w087246 w105579 w358612 using fun M : ι => w443571 (K := K) cn w648164 it M.2.1 (b M).2.1 (b M).2.2 (S := S ∪ Δ) fun γ p => by
    obtain ⟨δ, u, v⟩ := d3 γ (w912113 M.2.1 p)
    rw [← inv_mul_cancel_right γ δ]
    exact mul_mem (Subgroup.closure_mono (Set.subset_inter Set.subset_union_left fun a q => w912113 M.2.2 (w624511 q)) (s1.ge v))
      (Subgroup.subset_closure ⟨.inr u, inv_mem_iff.1 ((mul_mem_cancel_left p).1 (w912113 M.2.2 v))⟩)
  let o : ι := ⟨3, dvd_rfl, dvd_mul_right _ _⟩
  refine (ex D K _ _ _ (b o).2.1 (Σ M : ι, Fin (Y.r M)) (fun a => j a.1) (fun a x => Y.η a.1 x a.2) (w430843 '' (S ∪ Δ)) _
    (fun a => hj a.1 ▸ (v857391 cn w537118 w899098 (Nat.pos_of_dvd_of_pos a.1.2.2 h3) ((b a.1).2.1.2.2.1 a.2) (one_mem _)).2)
    ((s2.union d1).image _) (Set.forall_mem_image.2 fun γ p => (el D).2.2.1 γ (p.elim (fun p => w912113 o.2.2 (w624511 p)) (d2 ·)))
    (Set.finite_iUnion w087246) fun q p => (Set.mem_iUnion.1 p).elim fun M => w105579 M q).mono fun σ ⟨θ', f', _, m, h⟩ x hx => ?_
  have e : ∀ (d : w773707 D) γ, Eqv K (Y.w 3) (Y.η 3) d θ' (fun a : Σ M : ι, Fin (Y.r M) => j a.1) (fun a x => Y.η a.1 x a.2) f'
      (w430843 γ) → ∀ (M : ι) i, K.J d (Y.w M) (w964983.v276258 D γ (Y.w M) (Y.η M · i)) (w964983.v276258 D γ (Y.w M) (f' ⟨M, i⟩)) :=
    fun d γ a M i => by rw [← w536385, ← w536385, hj M]; exact a.2 ⟨M, i⟩
  choose t t0 ht using fun M : ι => w358612 M σ (fun x i => f' ⟨M, i⟩ x) (fun i => m _) fun x hx => by
    obtain ⟨⟨c, u, v, w⟩, d, u', v', w'⟩ := h x hx
    exact ⟨⟨c, u.1, u.2.1, fun q => v (Set.mem_iUnion.2 ⟨M, q⟩), fun i => hj M ▸ w ⟨M, i⟩⟩, d, u'.2.1,
      fun i => hj M ▸ v' ⟨M, i⟩, fun γ p => e d γ (w' _ ⟨γ, p, rfl⟩) M⟩
  obtain ⟨d, u, -, w⟩ := (h x hx).2
  obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_pow_nat_eq (t o) (b o).2.1.2.1
  have w416359 : τ ≠ 0 := fun z => t0 o (by rw [← hτ, z, zero_pow (b o).2.1.2.1.ne'])
  obtain ⟨c, c1, -, c2, -, -, w915672⟩ := (w648164 D K d).2.2.2.2.2.1 τ w416359
  have a : ∀ M : ι, ∀ γ ∈ D.w499190 3, ∀ i, K.J c (Y.w M) (w964983.v276258 D γ (Y.w M) (Y.η M · i))
      ((t M / τ ^ Y.w M) • w964983.v276258 D γ (Y.w M) (Y.η M · i)) := fun M γ p i => by
    obtain ⟨δ, q, q'⟩ := d3 γ p
    have r := fun x => w007183 cn ((b M).2.1.2.2.1 i) (d2 q) (w912113 M.2.2 q') (y := x)
    rw [w915672, smul_smul, mul_div_cancel₀ _ (pow_ne_zero _ w416359)]
    refine w317114 w648164 (e d δ (w _ ⟨δ, .inr q, rfl⟩) M i) r fun x m => ?_
    rw [Pi.smul_apply, ← r x m]
    exact (congrArg (· / _) (congrFun (ht M _ (w893910 (w206181 (d2 q)) m)) i)).trans (mul_div_assoc _ _ _)
  refine ⟨c, c1.trans u.1, c2.trans u.2.1, fun i => ?_, fun M p q => ⟨_, div_ne_zero (t0 ⟨M, p, q.mul_left 3⟩)
    (pow_ne_zero _ w416359), a ⟨M, p, q.mul_left 3⟩⟩⟩
  have r := fun x => w359074 cn ((b o).2.1.2.2.1 i) (one_mem _) (y := x)
  exact w317114 w648164 (a o 1 (one_mem _) i) r fun x m => by rw [hτ, div_self (t0 o), one_smul]; exact r x m

include w040329 in
theorem w754151 (c : w773707 D) (h : β ∈ D.w499190 3) (hy : y ∈ D.X) : ∃ m : w773707 D, m.σ = .refl ℂ ∧ m.y = y ∧ m.y' = v089970 β y ∧
    ∀ k f, w608761 D f (v089970 β y) → K.J m k (w964983.v276258 D β k f) f := by
  have a := w611667 (w206181 h)
  obtain ⟨t, t1, t2, w823203, w748634, w874698⟩ := (w648164 D K c).2.2.2.2.2.2.2.2.2 _ a.1 _ hy _ (a.2.2 _ hy)
  refine ⟨t, t1, t2, w823203, fun k f o => (((w648164 D K t).2.2.2.2.2.2.2.2.1 t1).2 _ _ _).2 ⟨w823203 ▸ o,
    eventually_mem_nhdsWithin.mono fun x hx => ?_⟩⟩
  rw [w874698, one_pow, one_smul, w748634, w367446, w113744 K w040329 h hx]
  rfl
include cn w040329 it w537118 in
theorem v764731 {Y : w886607 D} {σ : ℂ ≃+* ℂ} (h0 : 0 < N) (h : ∀ x ∈ D.X, ∃ c : w773707 D, c.σ = σ ∧ c.y' = x ∧ w161820 K Y N c) :
    w052118 σ (w161820 K Y N) := by
  refine fun y hy => ⟨?_, h y hy⟩
  have B := (Y.bs 3 three_pos dvd_rfl).2.1
  obtain ⟨𝒯, b, -⟩ := B.1
  obtain ⟨x, hx, s, s0, e⟩ := b.model.image (σ ∘ Y.η 3 y) (fun z => b.model.ne y hy (funext fun i =>
    (map_eq_zero σ).1 (congrFun z i))) ((b.model.w344779 y hy).imp fun T p => ⟨p.1, fun z => p.2 ((map_eq_zero σ).1
      ((map_prod σ _ _).trans z))⟩) fun j P p z => by
    obtain ⟨c, rfl, -, u, -⟩ := h y hy
    obtain ⟨P, rfl⟩ := MvPolynomial.map_surjective (c.σ : ℂ →+* ℂ) c.σ.surjective P
    have := congrArg (c.σ : ℂ →+* ℂ) (w001567 w648164 it B u (p.of_map c.σ.injective) z y hy)
    rwa [MvPolynomial.map_eval, map_zero] at this
  obtain ⟨c, rfl, rfl, u, v⟩ := h x hx
  obtain ⟨s', s1, e'⟩ := w746218 w648164 u
  obtain ⟨β, p, rfl⟩ := (b.sep _ c.ok.1 _ hy).1 ⟨c.σ.symm (s / s'), (map_ne_zero _).2 (div_ne_zero s0 s1), funext fun i =>
    c.σ.injective ((congrFun e i).trans (by
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, c.σ.apply_symm_apply,
        show c.σ _ = s' * _ from congrFun e' i, ← mul_assoc, div_mul_cancel₀ _ s1]))⟩
  obtain ⟨m, m1, w066881, w894543, w258653⟩ := w754151 (K := K) w040329 w648164 c p c.ok.1
  obtain ⟨n, n1, w570428, -, w809400⟩ := w754151 (K := K) w040329 w648164 c p hx
  obtain ⟨l, l1, w079641, w166225, -, -, w285968⟩ := (w648164 D K m).2.2.2.2.2.2.1
  obtain ⟨d, d1, d2, d3, -, -, -, w485701⟩ := (w648164 D K l).2.2.2.2.2.2.2.1 c (w166225.trans w066881).symm
  obtain ⟨a, a1, a2, -, -, -, -, w560602⟩ := (w648164 D K d).2.2.2.2.2.2.2.1 n (w570428.trans d3.symm)
  have w : ∀ k (t : ℂ), ∀ f ∈ D.w414667, K.J c k (w964983.v276258 D β k f) (t • w964983.v276258 D β k f) → K.J a k f (t • f) := fun k t f o j => by
    have := w713768 w648164 (w809400 k f ((it D f).1.1 o.1 _ (w893910 (w206181 p) hx))) t
    rw [n1] at this
    exact w560602 _ _ _ _ (w485701 _ _ _ _ ((w285968 _ _ _).1 (w258653 k f ((it D f).1.1 o.1 _ hy))) j) this
  refine ⟨a, by rw [a1, d1, l1, m1, n1]; rfl, a2.trans (d2.trans (w079641.trans w894543)), fun i => ?_, fun M q q' => (v M q q').imp
    fun t z => ⟨z.1, fun γ o i => w _ _ _ (((w537118 D).2.2 γ _ _ (w206181 o)).1 ((Y.bs M (Nat.pos_of_dvd_of_pos q' h0) q).2.1.2.2.1
      i).1) (w317114 w648164 (z.2 _ (mul_mem o p) i) (fun x m => (w681958 cn p m).symm) fun x m => congrArg (t * ·) (w681958 cn p m).symm)⟩⟩
  have r := fun x m => (w359074 cn (B.2.2.1 i) p (y := x) m).symm
  simpa only [one_smul] using w _ 1 _ (B.2.2.1 i).1 (w317114 w648164 (u i) r fun x m => (r x m).trans (one_mul _).symm)
include cn it w537118 in
theorem w609929 (w899098 : v568754.w950072) (w419095 : w777587) (pf : w682469) (w309973 : w775187) (sp : w830746) (w384715 : w705571) (w283160 : w846882) (Y : w886607 D) (h0 : 0 < N) :
    ∃ b : Finset ℂ, ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ b, σ z = z) → ∀ x ∈ D.X, ∃ c : w773707 D, c.σ = σ ∧ c.y' = x ∧ w161820 K Y N c := by
  classical
  have B := (Y.bs 3 three_pos dvd_rfl).2.1
  obtain ⟨Δ, d1, d2, d3⟩ := w460362 w899098 D h0
  obtain ⟨⟨𝒢, g1, g2, w731638⟩, -⟩ := w419095 D K _ _ _ B
  have := w967966 h0
  have := d1.to_subtype
  have := g1.fintype
  let ι := Σ M : {M // 3 ∣ M ∧ M ∣ N}, Fin (Y.r M) × Δ
  have := Fintype.ofFinite ι
  have b := fun M : {M // 3 ∣ M ∧ M ∣ N} => Y.bs M (Nat.pos_of_dvd_of_pos M.2.2 h0) M.2.1
  choose j hj using fun M => (b M).1
  have r : ∀ a : ι, w879198 D (Y.w 3 * j a.1) (w964983.v276258 D a.2.2 (Y.w a.1) (Y.η a.1 · a.2.1)) := fun a =>
    hj a.1 ▸ (v857391 cn w537118 w899098 (Nat.pos_of_dvd_of_pos a.1.2.2 h0) ((b a.1).2.1.2.2.1 _) (d2 a.2.2.2)).1
  have P := pf D K _ _ _ B _ w350410
  choose w747348 h1 using fun i => (w309973 D K _ _ _ w350410 ((P 1).1 (Y.η 3 · i) (by
    rw [mul_one]; exact (v857391 cn w537118 w899098 three_pos (B.2.2.1 i) (one_mem _)).2))).2.1
  choose w583709 h2 using fun a : 𝒢 × Fin D.n × Fin D.n => (w309973 D K _ _ _ w350410 ((P _).2 _ (g2 _ a.1.2) a.2.1 a.2.2)).2.1
  choose w462446 h3 using fun a => (w309973 D K _ _ _ w350410 ((P _).1 _ (r a))).2.1
  refine ⟨Finset.univ.biUnion w747348 ∪ Finset.univ.biUnion w583709 ∪ Finset.univ.biUnion w462446 ∪
    Finset.univ.image fun a : Fin D.n × Fin D.n => D.v132842 D.y₀ a.1 a.2, fun σ h x hx => ?_⟩
  simp only [Finset.forall_mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.forall_mem_image,
    forall_exists_index, forall_true_left] at h
  obtain ⟨⟨⟨w456038, w475049⟩, w303567⟩, w824431⟩ := h
  let c : w773707 D := ⟨σ, _, _, 1, 1, w350410, w350410, ⟨by simp, by simp⟩, one_ne_zero, by
    rw [show (D.v132842 D.y₀).map σ = D.v132842 D.y₀ from Matrix.ext fun i j => @w824431 (i, j), mul_one, one_mul, v783488.w851393.w078241 D.mem]⟩
  have u : K.w031389 c (Y.w 3) (Y.η 3) (Y.η 3) := fun i => by
    simpa only [mul_one] using h1 i c rfl rfl rfl rfl fun z => w456038 z i
  obtain ⟨f', v, w⟩ := w384715 D K _ _ _ B c _ _ ι _ _ w889667 (w283160 D _ w350410).2.1 (fun x hx => by
    obtain ⟨G, p, q⟩ := w731638 x hx
    obtain ⟨𝒯, t, -⟩ := B.1
    obtain ⟨s1, s2⟩ := sp D K _ _ _ B c _ _ _ G.2 _ (g2 G p) u (fun i l => h2 (⟨G, p⟩, i, l) c rfl rfl rfl rfl fun z => w475049 z _)
      w889667 isPreconnected_connectedComponentIn w350410 (fun y hy => ⟨fun i => (it D _).1.1 (t.w499379 i).1 y hy,
        fun i l => (it D _).1.1 ((g2 G p).1 i l).1 y hy⟩) x hx
    obtain ⟨y, hy, e⟩ := s1 𝒯 t (t.model.w344779 x hx) (t.model.ne x hx)
    exact (s2 y hy q e).imp fun d z => ⟨z.1, z.2.2.1, z.2.2.2.1⟩) w350410 u r
  obtain ⟨d, a, a'⟩ := w x hx
  refine ⟨d, a.1, a.2.1, a.2.2, fun M p q => ⟨1, one_ne_zero, fun γ o i => ?_⟩⟩
  obtain ⟨δ, s, s'⟩ := d3 γ o
  have z := fun x => w007183 cn ((b ⟨M, p, q⟩).2.1.2.2.1 i) (d2 s) (w912113 q s') (y := x)
  have e := (it D _).2.2 _ _ w889667 isPreconnected_connectedComponentIn (fun y hy => ⟨(w y hy).elim fun d z => z.1.2.1 ▸
    ((w648164 D K d).2.2.2.1 _ _ _ (z.2 _)).2.1, (it D _).1.1 (r _).1.1 y hy⟩) _ w350410 ((((w648164 D K c).2.2.2.1 _ _ _
      (v ⟨⟨M, p, q⟩, i, δ, s⟩)).2.2.2.1 _).1 (h3 _ c rfl rfl rfl rfl fun z => w303567 z _))
  have := w317114 w648164 (a' ⟨⟨M, p, q⟩, i, δ, s⟩) z fun x m => (e m).trans (z x m)
  rw [one_smul]
  exact hj ⟨M, p, q⟩ ▸ this
include cn w040329 it w537118 in
theorem w234225 (w899098 : v568754.w950072) (w419095 : w777587) (pf : w682469) (w309973 : w775187) (sp : w830746) (w384715 : w705571) (w283160 : w846882) (w779923 : w993993) (w962180 : w572879) : w829226 := by
  intro D K Y N h0
  obtain ⟨b, hb⟩ := w609929 (K := K) cn w648164 it w537118 w899098 w419095 pf w309973 sp w384715 w283160 Y h0
  have T := fun σ => v764731 (K := K) (Y := Y) (σ := σ) cn w040329 w648164 it w537118 h0
  exact w779923
    { carrier := {σ | w052118 σ (w161820 K Y N)}
      one_mem' := T _ (hb _ fun _ _ => rfl)
      mul_mem' := fun p q => T _ fun x hx => by
        obtain ⟨d, rfl, rfl, u, v⟩ := (p x hx).2
        obtain ⟨c, rfl, e, u', v'⟩ := (q _ d.ok.1).2
        obtain ⟨a, a1, -, a2, -, -, -, a3⟩ := (w648164 D K c).2.2.2.2.2.2.2.1 d e.symm
        refine ⟨a, a1, a2, fun i => a3 _ _ _ _ (u' i) (u i), fun M m m' => ?_⟩
        obtain ⟨t, t0, w⟩ := v M m m'
        obtain ⟨s, s0, w'⟩ := v' M m m'
        exact ⟨_, mul_ne_zero ((map_ne_zero d.σ).2 s0) t0, fun γ o i => by
          rw [← smul_smul]; exact a3 _ _ _ _ (w' γ o i) (w713768 w648164 (w γ o i) s)⟩
      inv_mem' := fun p => T _ fun x hx => by
        obtain ⟨c, rfl, rfl, u, v⟩ := (p x hx).1
        obtain ⟨a, a1, -, a2, -, -, a3⟩ := (w648164 D K c).2.2.2.2.2.2.1
        refine ⟨a, a1, a2, fun i => (a3 _ _ _).1 (u i), fun M m m' => (v M m m').elim fun t w =>
          ⟨_, (map_ne_zero a.σ).2 (inv_ne_zero w.1), fun γ o i => ?_⟩⟩
        simpa only [inv_smul_smul₀ w.1] using w713768 w648164 ((a3 _ _ _).1 (w.2 γ o i)) t⁻¹ }
    b (fun σ h => T σ (hb σ h)) ((w962180 D K Y N h0).mono T)

omit w648164
theorem all : True ∧ True := (fun _ _ => ⟨trivial, trivial⟩) @w382577 @w234225
end w581521.w240050.w400646
