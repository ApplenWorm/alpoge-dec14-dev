import P.M89343
import P.M96404
set_option autoImplicit false
noncomputable section
namespace w581521.w209888.w559729
open Matrix Set w581521.w476069.w473444 Filter Topology
open IsNilpotent (exp)
open E (w265173 w625294 v734540)
variable {n : ℕ}
section
variable {K : Type} [Field K] [CharZero K] {A A' : w103826 n K} {B B' g ω ε T : w427199 n K} {h s y : w295602 n K}
theorem v072991 {κ : Type} {W : κ → Submodule K (w295602 n K)} (t : ⨆ k, W k = ⊤) : ∃ B B' : w427199 n K, B * B' = 1 ∧ ∀ b, ∃ k, B *ᵥ Pi.single b 1 ∈ W k := by
  rw [Submodule.iSup_eq_span] at t
  obtain ⟨f, f1, -, f2⟩ := Submodule.exists_fun_fin_finrank_span_eq K (⋃ k, (W k : Set (w295602 n K)))
  have e : n = Module.finrank K (Submodule.span K (⋃ k, (W k : Set (w295602 n K)))) := by rw [t]; simp
  obtain ⟨B', q⟩ := (linearIndependent_cols_iff_isUnit (A := (of (f ∘ Fin.cast e))ᵀ).1 (f2.comp _ (Fin.cast_injective e))).exists_right_inv
  exact ⟨_, B', q, fun b => by rw [mulVec_single_one]; exact mem_iUnion.1 (f1 (Fin.cast e b))⟩
theorem w270753 (k : ∀ b, ∃ c : ℤ, T *ᵥ B *ᵥ Pi.single b 1 = (c : K) • B *ᵥ Pi.single b 1) : ∃ c, B * w833574 K c = T * B := by
  choose c hc using k
  exact ⟨c, Matrix.ext_of_mulVec_single fun b => by rw [← mulVec_mulVec, ← mulVec_mulVec, hc, w833574, w665387, mulVec_smul]⟩
theorem w418446.w471465 (t : w418446 T) : ∃ B B' c, B * B' = 1 ∧ B * w833574 K c = T * B :=
  let ⟨B, B', e, k⟩ := v072991 t; let ⟨c, f⟩ := w270753 fun b => (k b).imp fun _ => Module.End.mem_eigenspace_iff.1; ⟨B, B', c, e, f⟩
theorem w418446.gen (t : w418446 T) {μ : K} (a : y ∈ Module.End.maxGenEigenspace T.mulVecLin μ) : ∃ c : ℤ, T *ᵥ y = (c : K) • y := by
  obtain ⟨B, B', c, e, f⟩ := t.w471465
  obtain ⟨k, a⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 a
  obtain ⟨w, rfl⟩ : ∃ w, y = B *ᵥ w := ⟨B' *ᵥ y, by rw [mulVec_mulVec, e, one_mulVec]⟩
  have : ∀ k : ℕ, ((T.mulVecLin - μ • 1 : Module.End K _) ^ k) (B *ᵥ w) = B *ᵥ fun b => (c b - μ) ^ k * w b := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, LinearMap.sub_apply, mulVecLin_apply, mulVec_mulVec, ← f, ← mulVec_mulVec, LinearMap.smul_apply,
        Module.End.one_apply, ← mulVec_smul, ← mulVec_sub]
      congr 1; funext b
      rw [Pi.sub_apply, w833574, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]; ring
  have z := congrArg (B' *ᵥ ·) ((this k).symm.trans a)
  simp only [mulVec_mulVec, mul_eq_one_comm.1 e, one_mulVec, mulVec_zero] at z
  have q : ∀ b, w b ≠ 0 → (c b : K) = μ := fun b p => sub_eq_zero.1 (pow_eq_zero_iff'.1 ((mul_eq_zero.1 (congrFun z b)).resolve_right p)).1
  by_cases w579066 : w = 0
  · exact ⟨0, by simp [w579066]⟩
  obtain ⟨b, p⟩ := Function.ne_iff.1 w579066
  exact ⟨c b, by rw [mulVec_mulVec, ← f, ← mulVec_mulVec, w637413.1 (show w ∈ w734571 K c {c b} from fun a r => by_contra fun t =>
    r (Int.cast_injective ((q a t).trans (q b p).symm))), mulVec_smul]⟩
theorem w829584.w512929 (l : w829584 A) (h : w295602 n K) : ∃ B B' : w427199 n K, B * B' = 1 ∧ ∀ s, w413139 A h s → ∃ c, B * w833574 K c = A s * B := by
  have hh : A h *ᵥ h = 0 := funext fun a => self_eq_neg.1 (congrFun (l.alt h h) a)
  obtain ⟨B, B', e, k⟩ := v072991 (Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_forall_mapsTo
    (fun s : {s // w413139 A h s} => (A s.1).mulVecLin) (fun s t μ => Module.End.mapsTo_maxGenEigenspace_of_comm (LinearMap.ext fun v => by
      show A t.1 *ᵥ A s.1 *ᵥ v = A s.1 *ᵥ A t.1 *ᵥ v
      rw [mulVec_mulVec, mulVec_mulVec, sub_eq_zero.1 ((l.w059037 _ _).symm.trans (by
        rw [t.2.2 s.1 (by rw [l.alt, s.2.2 h hh, neg_zero]), map_zero]))]) μ)
    fun s => eq_top_iff.2 (s.2.1.ge.trans (iSup_le fun i => le_iSup_of_le (i : K) Module.End.eigenspace_le_maxGenEigenspace)))
  exact ⟨B, B', e, fun s p => w270753 fun b => let ⟨_, q⟩ := k b; p.1.gen ((Submodule.mem_iInf _).1 q ⟨s, p⟩)⟩
def w391106 (e : B * B' = 1) : w427199 n K →+* w427199 n K where
  toFun g := B' * g * B
  map_one' := by rw [mul_one, mul_eq_one_comm.1 e]
  map_mul' a b := by rw [mul_assoc (B' * a), ← mul_assoc B, ← mul_assoc B, e, one_mul, mul_assoc, mul_assoc, mul_assoc]
  map_zero' := by simp
  map_add' a b := by rw [mul_add, add_mul]
section
variable {e : B * B' = 1}
theorem w934488 (g) : w391106 e g = B' * g * B := rfl
theorem w211404 (g y) : w391106 e g *ᵥ B' *ᵥ y = B' *ᵥ g *ᵥ y := by rw [w934488, mulVec_mulVec, mul_assoc, e, mul_one, mulVec_mulVec]
theorem w554814 {e' : B' * B = 1} (g) : w391106 e' (w391106 e g) = g := by rw [w934488, w934488, ← mul_assoc, ← mul_assoc, e, one_mul, mul_assoc, e, mul_one]
variable (e)
include e
theorem v037707 (y : w295602 n K) : B *ᵥ B' *ᵥ y = y := by rw [mulVec_mulVec, e, one_mulVec]
theorem w020667 (x : w295602 n K) : ∃ y, x = B' *ᵥ y := ⟨_, (v037707 (mul_eq_one_comm.1 e) x).symm⟩
theorem inj {y' : w295602 n K} (z : B' *ᵥ y = B' *ᵥ y') : y = y' := by rw [← v037707 e y, z, v037707 e]
theorem w933500 (z : B' *ᵥ y = 0) : y = 0 := inj e (z.trans (mulVec_zero _).symm)
variable (A A') in
def w287700 : Prop := ∀ y, A' (B' *ᵥ y) = w391106 e (A y)
theorem w402764 (A : w103826 n K) : ∃ A', w287700 A A' e := ⟨w250711 B' (w566685 B (w717005 B A)), fun y => by rw [w807026, w312133, w064361, v037707 e, w934488, mul_assoc]⟩
variable {e} (ρ : w287700 A A' e)
include ρ
theorem w287700.symm (e' : B' * B = 1) : w287700 A' A e' := fun x => by rw [← v037707 e' x, ρ, w554814, v037707 e']
theorem w287700.v080706 (a : w954675 A g) : w954675 A' (w391106 e g) := fun x => by
  obtain ⟨y, rfl⟩ := w020667 e x; rw [w211404, ρ, ρ, ← map_mul, ← map_mul, a]
theorem w287700.v325187 (a : ω ∈ w201609 A) : w391106 e ω ∈ w201609 A' := w327887.2 fun x => by
  obtain ⟨y, rfl⟩ := w020667 e x; rw [ρ, ← map_mul, ← map_mul, w327887.1 a]
theorem w287700.v182749 (a : g ∈ w271790 A ε) : w391106 e g ∈ w271790 A' (w391106 e ε) := ⟨w068510 (P := fun g => w391106 e g ∈ w236054 A') (by rw [map_one]; exact one_mem _)
  (fun z p => Submonoid.subset_closure ⟨B' *ᵥ z, by rw [ρ]; exact ⟨p.map _, p.map_exp _⟩⟩) (fun _ _ p q => by rw [map_mul]; exact mul_mem p q) a.1,
  by rw [← map_one (w391106 e), ← map_sub, ← map_mul, a.2]⟩
theorem w287700.w648733 (a : w413139 A h s) : w413139 A' (B' *ᵥ h) (B' *ᵥ s) := by
  obtain ⟨C, C', c, p, q⟩ := a.1.w471465
  refine ⟨w055904 (g := B' * C) (g' := C' * B) (c := c) (by rw [mul_assoc, ← mul_assoc C, p, one_mul, mul_eq_one_comm.1 e]) (by
    rw [ρ, w934488, mul_assoc, q, mul_assoc, ← mul_assoc B, e, one_mul, mul_assoc]), fun x z => ?_⟩
  obtain ⟨y, rfl⟩ := w020667 e x
  rw [ρ, w211404] at z ⊢
  rw [a.2 y (w933500 e z), mulVec_zero]
theorem w287700.la (l : w829584 A) : w829584 A' := by
  refine ⟨fun x y => ?_, fun x y => ?_, fun x z => ?_⟩ <;> obtain ⟨x, rfl⟩ := w020667 e x
  · obtain ⟨y, rfl⟩ := w020667 e y; rw [ρ, ρ, w211404, w211404, l.alt, mulVec_neg]
  · obtain ⟨y, rfl⟩ := w020667 e y; rw [ρ, w211404, ρ, ρ, l.w059037, map_sub (w391106 e), map_mul (w391106 e), map_mul (w391106 e)]
  · rw [l.nd x fun y => by rw [← z (B' *ᵥ y), ρ, ρ, ← map_mul (w391106 e), w934488, trace_mul_cycle, e, one_mul], mulVec_zero]
end
theorem w949285 {Λ : w148367 n} (a : ∀ α : w427199 n ℚ, (∀ z, α * ad Λ ℚ z = ad Λ ℚ z * α) → g * α.map Rat.cast = α.map Rat.cast * g)
    (w : ω ∈ w201609 (L.w447472 Λ K)) : Commute ω g := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ K
  have m : ∀ (φ : K →ₗ[ℚ] ℚ) (q : ℚ) x, φ (q * x) = q * φ x := fun φ q x => by rw [← Rat.smul_def, map_smul, smul_eq_mul]
  rw [show ω = ∑ i ∈ Finset.univ.biUnion fun p : Fin n × Fin n => (b.repr (ω p.1 p.2)).support, b i • (ω.map (b.coord i)).map Rat.cast from
    Matrix.ext fun s t => by
      rw [Matrix.sum_apply, ← b.linearCombination_repr (ω s t), Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
        (Finset.subset_biUnion_of_mem (fun p : Fin n × Fin n => (b.repr (ω p.1 p.2)).support) (Finset.mem_univ (s, t))) _ (by simp)]
      exact Finset.sum_congr rfl fun i _ => (Rat.smul_def _ _).trans (mul_comm _ _)]
  refine Commute.sum_left _ _ _ fun i _ => Commute.smul_left (a _ fun z => Matrix.ext fun s t => ?_).symm _
  have e : L.w447472 Λ K (fun i => (z i : K)) = (ad Λ ℚ z).map Rat.cast := Matrix.ext fun s t => by
    rw [← L.w945512]; simp [ad, Matrix.sum_apply]
  have := congrArg (b.coord i) (w536605 (e ▸ w327887.1 w fun i => (z i : K)) s t)
  simp only [Matrix.mul_apply, map_sum, map_apply, mul_comm (ω _ _), m] at this ⊢
  rw [this]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
end

variable {p : ℕ} [Fact p.Prime]
theorem w058800 (ex : w926680.w507658) (fx : w123404) {A : w103826 n ℚ_[p]} {ε : w427199 n ℚ_[p]} {h : w295602 n ℚ_[p]} (l : w829584 A) (t : w418446 (A h)) (w481399 : ε ∈ w201609 A)
    (idem : ε * ε = ε) (fix : ε *ᵥ h = h) (w397363 : ∀ ω ∈ w201609 A, ∀ y, ε *ᵥ y = y → y ≠ 0 → ω *ᵥ y = 0 → ω * ε = 0)
    (w883369 : ∀ b, ε *ᵥ b = b → A h *ᵥ b = 0 → b ∈ Submodule.span ℚ_[p] {v | ∃ ω ∈ w201609 A, ∃ s, w413139 A h s ∧ v = ω *ᵥ s})
    (G : Subgroup (w427199 n ℚ_[p])ˣ) (g1 : ∀ g ∈ G, w954675 A g.1 ∧ ∀ ω ∈ w201609 A, Commute ω g.1)
    (g2 : ∀ g : (w427199 n ℚ_[p])ˣ, g.1 ∈ w271790 A ε → g ∈ G) (w731638 : ∀ g ∈ G, w732326 1 ((1 - ε) * g.1)) :
    ∃ C : ℝ, ∀ Δ ≤ G, (∃ R, ∀ g ∈ Δ, w732326 R g.1) → ∃ x ∈ w271790 A ε, ∃ x', x * x' = 1 ∧ ∀ g ∈ Δ, w732326 C (x * g.1 * x') := by
  obtain ⟨B, B', e, k⟩ := l.w512929 h
  have e' := mul_eq_one_comm.1 e
  obtain ⟨A', ρ⟩ := w402764 e A
  have ρ' := ρ.symm e'
  have w845117 : ∀ s, w413139 A h s → ∃ c, A' (B' *ᵥ s) = w833574 _ c := fun s q => (k s q).imp fun c f => by
    rw [ρ, w934488, mul_assoc, ← f, ← mul_assoc, e', one_mul]
  obtain ⟨d, hd⟩ := w845117 h ⟨t, fun _ => id⟩
  have σ : w467740 A' (w391106 e ε) (B' *ᵥ h) d := by
    refine ⟨ρ.la l, hd, ρ.v325187 w481399, by rw [← map_mul, idem], by rw [w211404, fix], fun ω w y a b c => ?_, fun y a b => ?_, fun y a => ?_⟩ <;>
      obtain ⟨y, rfl⟩ := w020667 e y
    · rw [← w554814 (e := e') (e' := e) ω] at c ⊢
      rw [w211404] at a c
      rw [← map_mul, w397363 _ (ρ'.v325187 w) y (inj e a) (fun z => b (by rw [z, mulVec_zero])) (w933500 e c), map_zero]
    · rw [ρ] at b
      rw [w211404] at a b
      refine Submodule.span_le.2 ?_ (Submodule.apply_mem_span_image_of_mem_span B'.mulVecLin (w883369 y (inj e a) (w933500 e b)))
      rintro _ ⟨_, ⟨ω, w, s, q, rfl⟩, rfl⟩
      exact Submodule.subset_span ⟨_, ρ.v325187 w, _, ρ.w648733 q, (w211404 ω s).symm⟩
    · exact w845117 y (by simpa only [v037707 e] using ρ'.w648733 a)
  obtain ⟨c, b⟩ := w548654.1 (w989057.const (ι := Unit) B)
  obtain ⟨c', b'⟩ := w548654.1 (w989057.const (ι := Unit) B')
  obtain ⟨φ, p1⟩ : ∃ φ : (w427199 n ℚ_[p])ˣ →* (w427199 n ℚ_[p])ˣ, ∀ g, (φ g).1 = w391106 e' g.1 := ⟨Units.map (w391106 e').toMonoidHom, fun _ => rfl⟩
  obtain ⟨ψ, w042049⟩ : ∃ φ : (w427199 n ℚ_[p])ˣ →* (w427199 n ℚ_[p])ˣ, ∀ g, (φ g).1 = w391106 e g.1 := ⟨Units.map (w391106 e).toMonoidHom, fun _ => rfl⟩
  have p2 : ∀ g, g.1 = w391106 e (φ g).1 := fun g => by rw [p1, w554814]
  have w841755 : ∀ x ∈ w271790 A' (w391106 e ε), w391106 e' x ∈ w271790 A ε := fun x q => by have := ρ'.v182749 q; rwa [w554814] at this
  have w910061 : ∀ {R g}, w732326 R g → w732326 (n * (n * (c' * R) * c)) (w391106 e g) := fun q => w982220 (w982220 (b' ()) q) (b ())
  obtain ⟨C, hC⟩ := σ.v537254 ex fx (G.comap φ) (fun g q => by
      rw [p2 g]
      refine ⟨ρ.v080706 (g1 _ q).1, fun ω w => ?_⟩
      rw [← w554814 (e := e') (e' := e) ω]
      exact ((g1 _ q).2 _ (ρ'.v325187 w)).map (w391106 e))
    (fun g q => g2 (φ g) (by rw [p1]; exact w841755 _ q)) (w548654.2 ⟨n * (n * (c' * 1) * c), fun g => by
      rw [p2 g.1, ← map_one (w391106 e), ← map_sub, ← map_mul]
      exact w910061 (w731638 _ g.2)⟩)
  refine ⟨n * (n * (c * C) * c'), fun Δ q ⟨R, r⟩ => ?_⟩
  obtain ⟨x, x1, x', w838305, w862646⟩ := hC (Δ.comap φ) (Subgroup.comap_mono q) ⟨n * (n * (c' * R) * c), fun g a => by rw [p2 g]; exact w910061 (r _ a)⟩
  refine ⟨w391106 e' x, w841755 x x1, w391106 e' x', by rw [← map_mul, w838305, map_one], fun g a => ?_⟩
  rw [← w554814 (e := e) (e' := e') g.1, ← map_mul, ← map_mul, ← w042049]
  exact w982220 (w982220 (b ()) (w862646 (ψ g) (by
    rwa [Subgroup.mem_comap, show φ (ψ g) = g from Units.ext (by rw [p1, w042049, w554814])]))) (b' ())
theorem w011979 {a b : w427199 n ℚ_[p]} (s : w732326 1 a) (t : w732326 1 b) : w732326 1 (a * b) := w138027 (S := PadicInt.subring p) s t
theorem w514705 {a b : w427199 n ℚ_[p]} (s : w732326 1 a) (t : w732326 1 b) : w732326 1 (a + b) := fun i j => (PadicInt.subring p).add_mem (s i j) (t i j)
theorem w821477 : w732326 1 (1 : w427199 n ℚ_[p]) := fun i j => by rw [one_apply]; split_ifs <;> simp
theorem w275241 {F : w427199 n ℚ_[p] → w427199 n ℚ_[p]} {x} (c : ContinuousAt F x) : ∀ᶠ g in 𝓝 x, w732326 1 (F g - F x) :=
  eventually_all.2 fun i => eventually_all.2 fun j => (Metric.tendsto_nhds.1 (((continuous_apply_apply i j).tendsto _).comp c) 1
    one_pos).mono fun _ q => ((dist_eq_norm _ _).symm.trans_lt q).le
theorem w269423 (w883369 : w234091.w792789) {D : w063846} (s : W.v699051 D) : E.w102596 D := fun a z => by
  obtain ⟨⟨U, c1, c2, w915672⟩, -⟩ := w883369 D
  obtain ⟨t, y, -⟩ := w915672 _ (mem_connectedComponentIn D.mem)
  rcases s.2 U fun x v q => by
    obtain ⟨u, p, w, r, rfl⟩ := Submodule.mem_sup.1 (show x ∈ U ⊔ D.w481399 U by rw [c1.sup_eq_top]; trivial)
    rw [L.w512220, add_mulVec, L.w605519 w, L.w860166.1 r v q, neg_zero, add_zero]
    exact t.1.2.1 u p v q with rfl | rfl
  · exact (s.1 ((L.w934931 (W := ⊥)).2 (fun x q => by rw [(Submodule.mem_bot ℚ).1 q]; exact funext fun _ => Rat.cast_zero) y)).elim
  · exact (Submodule.eq_bot_iff _).1 (eq_bot_of_top_isCompl c1) a ((c2 a).2 z)

theorem w528758 {Λ : w148367 n} {R : Type} [CommRing R] (i) : ad Λ R (Pi.single i 1) = (Λ.c i).map (Int.cast : ℤ → R) := by simp [ad, Pi.single_apply]
theorem w774944 (ex : w926680.w507658) (fx : w123404) (w110666 : E.w416950) (w883369 : w234091.w792789) : w033312 := by
  intro D p _ M ε w942729 w654583 cp _ ⟨⟨idem, w481399, w544947⟩, be⟩ _ ⟨h, fix, t, sp⟩
  have l : w829584 (L.w447472 D.L ℚ_[p]) := ⟨L.w605519, L.w343292, fun y z => v253188 (L.w084195 D.mem) fun x => (L.w891079 x y).trans (z x)⟩
  have ce : ε ∈ w201609 (L.w447472 D.L ℚ_[p]) := w327887.2 fun x => (w481399 x).symm
  have c1 := sub_mem (one_mem _) ce
  have w694113 : (1 - ε) * (1 - ε) = 1 - ε := by rw [mul_sub, mul_one, sub_mul, idem, one_mul, sub_self, sub_zero]
  have w277002 : w732326 1 (1 - ε) := fun i j => (PadicInt.subring p).sub_mem (w821477 i j) (be i j)
  have w221899 : ∀ {a b : w427199 D.n ℚ_[p]}, Commute (1 - ε) a → w732326 1 ((1 - ε) * a) → w732326 1 ((1 - ε) * b) → w732326 1 ((1 - ε) * (a * b)) := fun c s t => by
    have := w011979 s t
    rwa [mul_assoc, ← mul_assoc _ (1 - ε), ← c.eq, ← mul_assoc, ← mul_assoc, w694113, mul_assoc] at this
  have m768693 : ∀ {x x' : w427199 D.n ℚ_[p]}, (1 - ε) * x = 1 - ε → x * x' = 1 → (1 - ε) * x' = 1 - ε := fun a b => by
    conv_lhs => rw [← a, mul_assoc, b, mul_one]
  let G : Subgroup (w427199 D.n ℚ_[p])ˣ :=
    { carrier := {g | (w954675 (L.w447472 D.L ℚ_[p]) g.1 ∧ ∀ ω ∈ w201609 (L.w447472 D.L ℚ_[p]), Commute ω g.1) ∧ w732326 1 ((1 - ε) * g.1) ∧ w732326 1 ((1 - ε) * g⁻¹.1)}
      one_mem' := ⟨⟨l.v665522 (one_mem _), fun ω _ => .one_right ω⟩, w011979 w277002 w821477, w011979 w277002 w821477⟩
      mul_mem' := fun a b => ⟨⟨a.1.1.mul b.1.1, fun ω w => (a.1.2 ω w).mul_right (b.1.2 ω w)⟩, w221899 (a.1.2 _ c1) a.2.1 b.2.1,
        w221899 (b.1.2 _ c1).units_inv_right b.2.2 a.2.2⟩
      inv_mem' := fun {g} a => ⟨⟨a.1.1.v308409 g.mul_inv, fun ω w => (a.1.2 ω w).units_inv_right⟩, a.2.2, a.2.1⟩ }
  obtain ⟨C, hC⟩ := w058800 ex fx l t ce idem fix (fun ω w y a b c => Matrix.ext_of_mulVec_single fun j => by
      rw [← mulVec_mulVec, zero_mulVec]
      refine (w544947.2 (y := LinearMap.ker ω.mulVecLin ⊓ LinearMap.range ε.mulVecLin) ⟨fun z => b ((Submodule.eq_bot_iff _).1 z y ⟨c, y, a⟩),
        eq_top_iff.2 (le_iInf₂ ?_)⟩ inf_le_right ⟨_, rfl⟩).1
      rintro _ ⟨q, v, rfl⟩ x -
      refine ⟨?_, ad D.L _ v *ᵥ x, (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ x) (l.w112261 ce v).symm)⟩
      show ω *ᵥ L.w447472 D.L ℚ_[p] (ε *ᵥ v) *ᵥ x = 0
      rw [mulVec_mulVec, ← l.w112261 w, show ω *ᵥ ε *ᵥ v = 0 from q, map_zero, zero_mulVec])
    (fun b x y => Submodule.span_mono (by
      rintro _ ⟨ω, w, s, s1, -, s2, rfl⟩
      refine ⟨_, w327887.2 fun x => ?_, s, ⟨s1, s2⟩, rfl⟩
      rw [w656361, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_mul_assoc, mul_smul_comm, show L.w447472 D.L ℚ_[p] (Pi.single i 1) = E.w590302.v083616 _ (ad D.L ℚ (Pi.single i 1)) by
        rw [← L.w945512, w528758, w528758]; ext; simp]
      exact congrArg _ ((map_mul (E.w590302.v083616 _) _ ω).symm.trans ((congrArg _ (w _).symm).trans (map_mul (E.w590302.v083616 _) ω _)))) (sp b x y))
    G (fun _ a => a.1) (fun g a => ⟨⟨l.v665522 a.1, fun ω => w581442 a.1⟩, a.2.symm ▸ w277002, (m768693 a.2 g.mul_inv).symm ▸ w277002⟩) fun _ a => a.2.1
  refine ⟨D.n * (D.n * (1 * C) * 1), fun 𝒞 R a => ?_⟩
  obtain ⟨x, x1, x', w838305, w862646⟩ := hC 𝒞 (fun g q => ⟨⟨(a g q).1.2, fun ω => w949285 (a g q).2.1⟩, (a g q).2.2, (a _ (inv_mem q)).2.2⟩) R
  have cl : x ∈ (E.w590302.v482476 p D M).topologicalClosure := w068510 (P := (· ∈ (E.w590302.v482476 p D M).topologicalClosure)) (one_mem _)
    (fun z k => (Metric.mem_closure_iff (α := Fin D.n → Fin D.n → ℚ_[p])).2 fun η q => by
      obtain ⟨α, s, r⟩ := w110666 D p M z (w269423 w883369 w942729) (by omega) cp k η q
      exact ⟨_, ⟨α, s, rfl⟩, (dist_pi_lt_iff q).2 fun i => (dist_pi_lt_iff q).2 fun j => (dist_eq_norm' _ _).trans_lt (r i j)⟩)
    (fun _ _ => mul_mem) x1.1
  have ci : ContinuousAt Inv.inv x := continuousAt_matrix_inv x (by
    rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ (isUnit_det_of_right_inverse w838305).ne_zero)
  obtain ⟨_, ⟨β, s, rfl⟩, r1, r2, w080042, w773159⟩ := ((mem_closure_iff_frequently.1 cl).and_eventually ((w275241 continuousAt_id).and ((w275241 ci).and
    ((w275241 (F := (· * x')) (continuousAt_id.mul continuousAt_const)).and (w275241 (F := fun g => x * g⁻¹) (continuousAt_const.mul ci)))))).exists
  obtain ⟨-, β', -, i, -⟩ := (E.w590302.w933283 (Fact.out : p.Prime).pos).1 s
  have iq : (E.w590302.v083616 ℚ_[p] β)⁻¹ = v734540 β⁻¹ := by
    rw [inv_eq_right_inv i]; exact inv_eq_right_inv ((map_mul (E.w590302.v083616 _) β β').symm.trans (by rw [i, map_one]))
  simp only [iq, inv_eq_right_inv w838305, w838305, id] at r1 r2 w080042 w773159
  have w198004 : ∀ {a b : w427199 D.n ℚ_[p]}, (1 - ε) * b = 1 - ε → w732326 1 (a - b) → w732326 1 (ε + (1 - ε) * a) := fun q r => by
    convert w514705 w821477 (w011979 w277002 r) using 1; rw [mul_sub, q]; abel
  refine ⟨β, ⟨s, w198004 x1.2 r1, w198004 (m768693 x1.2 w838305) r2⟩, fun g q => ?_⟩
  convert w982220 (w982220 (w514705 w080042 w821477) (w862646 g q)) (w514705 w773159 w821477) using 1
  have w023185 : ∀ a, x' * (x * a) = a := fun a => by rw [← mul_assoc, mul_eq_one_comm.1 w838305, one_mul]
  simp only [sub_add_cancel, mul_assoc, w023185]
  rfl

end w581521.w209888.w559729
