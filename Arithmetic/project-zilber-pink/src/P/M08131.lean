import P.M23222

set_option autoImplicit false
noncomputable section
namespace w581521.w240050.S
open Matrix Complex Filter Topology MvPolynomial
open w810138 (w478944)
open w964983.P (E w902096 w171605 w667821 w611667 w893910 w350410)
variable {D : w063846} (K : w151962 D) {x y : w295602 D.n ℝ} {f : w585939 D} {k m r : ℕ} {S : Set (w295602 D.n ℝ)} {s : ℂ}

theorem w635735 (M : Matrix (Fin K.N) (Fin D.n) ℂ) (q : ℂ × (Fin K.N → ℂ)) : AnalyticAt ℂ (fun q => (M * K.v795964 q).det) q :=
  (w605494 (𝓡 := w252624 q) (F := fun q => M * K.v795964 q) fun _ _ => w496204 (fun _ => analyticAt_const) fun l => w496204
    (N.w019269.w863079.e2 (v := fun q : ℂ × (Fin K.N → ℂ) => K.B *ᵥ q.2) (fun i => w496204 (W := fun j _ => K.B i j) (W' := fun j (q : ℂ × (Fin K.N → ℂ)) => q.2 j) (fun _ => analyticAt_const)
      (analyticAt_pi_iff.1 analyticAt_snd)) l) fun _ => analyticAt_const).1
theorem v403300 (w393737 : w950512) (s0 : s ≠ 0) (v : Fin K.N → ℂ) : Function.Surjective (K.V · (s, v)) := fun ⟨a, w⟩ => by
  have := ((w393737 D K).2.1 (s, v)).1.map_add (a / s, 0) (0, K.B *ᵥ w)
  refine ⟨_, this.trans ?_⟩
  rw [((w393737 D K).2.1 (s, v)).2]
  simp [w151962.V, L.w611040, mul_div_cancel₀ _ s0]

variable {θ θ' : w295602 D.n ℝ → Fin r → ℂ} {G G' : w295602 D.n ℝ → w427199 D.n ℂ}
theorem w946033 (w266215 : w367718) (w393737 : w950512) (w367541 : w410158) (w764832 : w920562) (c : w773707 D) (w630743 : K.w031389 c k θ θ')
    (w030712 : ∀ a b, K.J c (k * m) (G · a b) (G' · a b)) (op : v522024 D S) (pc : IsPreconnected S) (m0 : c.y' ∈ S)
    (ho : ∀ x ∈ S, (∀ i, w608761 D (θ' · i) x) ∧ ∀ a b, w608761 D (G' · a b) x) : ∀ q ∈ w915899 K S,
    (∀ P, (∀ q ∈ w915899 K D.X, eval (fun i => K.hat k (θ · i) q) P = 0) → eval₂ (c.σ : ℂ →+* ℂ) (fun i => K.hat k (θ' · i) q) P = 0) ∧
    ∀ Q, (∀ q ∈ w915899 K D.X, w718370 K Q k m (.id ℂ) 1 θ G (v407895 K · q) q) →
      w718370 K Q k m c.σ c.h θ' G' (fun L => K.lam c * q.1⁻¹ * (L.map c.σ * c.h⁻¹ * K.v795964 q).det) q := fun q hq => by
  obtain ⟨⟨w421901, s0⟩, a1, a2, -⟩ := w266215 _ _ K.V (w393737 D K).1 c.σ c.τ (1, K.cd c.y) (c.s, K.cd c.y')
  obtain ⟨𝒮, hS⟩ : ∃ 𝒮 : Subring ((ℂ × (Fin K.N → ℂ) → ℂ) × (ℂ × (Fin K.N → ℂ) → ℂ)), ∀ F F', (F, F') ∈ 𝒮 ↔
      K.G c F F' ∧ AnalyticOnNhd ℂ F' (w915899 K S) := ⟨w421901 ⊓ ⨅ q : w915899 K S, (w252624 q.1).toSubring.comap (RingHom.snd _ _),
    fun F F' => and_congr (s0 _) (Subring.mem_iInf.trans Subtype.forall)⟩
  have T : ∀ a ∈ 𝒮, (∀ q ∈ w915899 K D.X, a.1 q = 0) → a.2 q = 0 := fun a u z =>
    ((hS a.1 a.2).1 u).2.eqOn_zero_of_preconnected_of_eventuallyEq_zero (z₀ := (c.s, K.cd c.y')) ((isConnected_compl_singleton_of_one_lt_rank
      (by simp) 0).isPreconnected.prod (pc.image _ (K.w464246.2.mono fun x h => (op x h).1))) ⟨c.ok.2.2.2.1, _, m0, rfl⟩
      ((a2 _ _ ((hS a.1 a.2).1 u).1).2.2.2 ((v403300 K w393737 c.ok.2.2.2.1 _).comp (w367541 D K c).2.1.2)
        (Eventually.mono (w791361 K w889667 c.ok.1 one_ne_zero) z)) hq
  have cs := fun a => (hS _ _).2 ⟨a1 a, analyticOnNhd_const⟩
  have w464246 : ∀ k f, (∀ x ∈ S, w608761 D f x) → AnalyticOnNhd ℂ (K.hat k f) (w915899 K S) := fun k f h => by
    rintro ⟨s, _⟩ ⟨-, x, hx, rfl⟩
    exact w151830 K (op x hx).1 (h x hx)
  have h1 := fun i => (hS _ _).2 ⟨w630743 i, w464246 _ _ fun x h => (ho x h).1 i⟩
  have h2 := fun i j => (hS _ _).2 ⟨w030712 i j, w464246 _ _ fun x h => (ho x h).2 i j⟩
  have h3 : ∀ l F F', (F, F') ∈ 𝒮 → (w269440 K.V (0, 1 *ᵥ Pi.single l 1) F, w269440 K.V (0, c.h *ᵥ Pi.single l 1) F') ∈ 𝒮 :=
    fun l F F' u => by
      have e : c.τ (0, 1 *ᵥ Pi.single l 1) = (0, c.h *ᵥ Pi.single l 1) := Prod.ext (map_zero c.σ)
        (congrArg (c.h *ᵥ ·) (funext fun i => by simp [Pi.single_apply, one_apply, apply_ite c.σ]))
      exact (hS _ _).2 ⟨e ▸ (a2 _ _ ((hS _ _).1 u).1).1 _, fun q h => w562755 (((hS _ _).1 u).2 q h) ((w393737 D K).1 _ _)⟩
  refine ⟨fun P => T _ (w132371 (σ := c.σ) cs h1 P), fun Q => v159054 (Q := Q) (α := D.L.c) (B := K.B.map star) (k := k) (σ := c.σ) (ω := v407895 K) (ω' := fun L q => K.lam c * q.1⁻¹ *
    (L.map c.σ * c.h⁻¹ * K.v795964 q).det) cs T h1 h2 (fun l i => h3 l _ _ (h1 i)) (fun l i j => h3 l _ _ (h2 i j)) fun L =>
      (hS _ _).2 ⟨?_, fun q h => (analyticAt_const.mul (analyticAt_fst.inv h.1)).mul (w635735 K _ q)⟩⟩
  obtain ⟨f1, f2, w207706⟩ := w764832 D K c
  exact (a2 _ _ ((s0 _).1 (mul_mem ((s0 (_, _)).2 ((a2 _ _ w207706).2.1 one_ne_zero)) (w376406 (σ := c.σ) (fun a => (s0 _).2 (a1 a))
    (fun i a => (s0 (_, _)).2 (f2 i a)) L)))).2.2.1 _ _ .rfl
      (((w635735 K _ _).continuousAt.eventually_ne f1).mono fun q h => w824927 h _ _ _ _ _)

theorem w124419 (ch : N.w722121) (w109143 : N.w781405) (w266215 : w367718) (w393737 : w950512) (w367541 : w410158) (w419095 : w777587) (it : w291498) (w764832 : w920562) : w830746 := by
  intro D K k r θ bs c θ' m G G' S hG w630743 w030712 op pc m0 ho x hx
  have sp := w946033 K w266215 w393737 w367541 w764832 c w630743 w030712 op pc m0 ho
  have hX := (op x hx).1
  refine ⟨fun 𝒯 b ⟨T, t1, t2⟩ n => ?_, fun y hy d ⟨a, a0, e⟩ => ?_⟩
  · obtain ⟨y, hy, s, s0, e⟩ := b.model.image (c.σ.symm ∘ θ' x) (fun z => n (funext fun i => by simpa using congrFun z i))
      ⟨T, t1, (map_prod c.σ.symm _ _).symm.trans_ne ((map_ne_zero _).2 t2)⟩ fun j P p z => by
        have := (sp (1, K.cd x) ⟨one_ne_zero, x, hx, rfl⟩).1 P (by
          rintro ⟨s, _⟩ ⟨-, x, hx, rfl⟩
          simp only [w553587 K hx]
          exact (w387345 p _ (θ x)).trans (by rw [z x hx, mul_zero]))
        simp only [w553587 K hX, one_pow, one_mul] at this
        refine (map_eq_zero (c.σ : ℂ →+* ℂ)).1 ((eval₂_comp_left _ (.id ℂ) _ P).trans (Eq.trans ?_ this))
        exact congrArg (eval₂ _ · P) (funext fun i => c.σ.apply_symm_apply _)
    refine ⟨y, hy, (c.σ s)⁻¹, by simpa using s0, funext fun i => (eq_inv_mul_iff_mul_eq₀ (by simpa using s0)).2 ?_⟩
    exact (map_mul c.σ _ _).symm.trans (c.σ.symm_apply_eq.1 (congrFun e i)).symm
  obtain ⟨s, rfl⟩ := IsAlgClosed.exists_pow_nat_eq a bs.2.1
  have s0 := ne_zero_pow bs.2.1.ne' a0
  obtain ⟨ho', Q, hQ⟩ := w333840 K ch w109143 it w393737 w419095 bs hG
  obtain ⟨R, hR⟩ := v500975 K w393737 Q k m
  have w368920 : (fun i => K.hat k (θ' · i) (s, K.cd x)) = c.σ ∘ fun i => K.hat k (θ · i) (1, K.cd y) := by
    simp only [w553587 K hX, w553587 K hy, one_pow, one_mul]
    exact e.symm
  have w649985 := (sp (s, K.cd x) ⟨s0, x, hx, rfl⟩).2 Q hQ
  rw [w718370, w368920] at w649985
  have eg := (w753946 K (k := k * m) (s := 1) hy G).trans (by rw [one_pow, one_smul] : _ = G y)
  obtain ⟨w, w247127, w187560, w850106, w392929, w705478⟩ := v779970 c.σ bs.2.1 (hQ (1, K.cd y) ⟨one_ne_zero, y, hy, rfl⟩) w649985
    ((congrArg det (w753946 K hX G')).trans_ne ((det_smul _ _).trans_ne (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ s0)) d)))
    (mul_ne_zero (w367541 D K c).1 (inv_ne_zero s0)) c.ok.2.2.1.1 (w908218 K).2
    (by simp only [v407895, w210809 K hy, (v795964 K hy ch w109143).2.2, det_one, inv_one, one_mul])
    ((congrArg _ (w210809 K hX)).trans (v795964 K hX ch w109143).2.2) (eg.symm ▸ w676138 K hy ch w109143 (hG.2 y hy).1) fun _ => rfl
  have w231367 := w187560
  rw [eg, w753946 K hX] at w231367
  have d1 : (G y).det ≠ 0 := fun z => mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ s0)) d (by
    rw [← det_smul, ← w231367, det_mul]
    exact mul_eq_zero_of_right _ ((c.σ.map_det _).symm.trans (by rw [z, map_zero])))
  have c1 := hR (.id ℂ) 1 θ G _ 1 det_one w889667 ho' (fun q h => ⟨_, hQ q h⟩) 1 one_ne_zero y hy d1
  have c2 := hR c.σ c.h θ' G' S w w247127 op ho (fun q h => ⟨_, (sp q h).2 Q hQ⟩) s s0 x hx d
  simp only [w397363] at c1
  refine ⟨⟨c.σ, y, x, c.h * w, s, hy, hX, N.w019269.w165106 c.ok.2.2.1 ⟨w247127 ▸ isUnit_one, w850106⟩, s0, ?_⟩, rfl, rfl, rfl,
    fun i => (w266215 _ _ K.V (w393737 D K).1 _ _ _ _).2.2.2.1 (Set.range (fun j => (v761038 K k m θ G 1 j, v761038 K k m θ' G' w j)) ∪
      Set.range fun a : ℂ => (fun _ => a, fun _ => c.σ a)) ?_ (_, _) (.inl ⟨.inl i, rfl⟩), ?_, ?_⟩
  · have : D.v132842 x * (c.h * w * (E D y * K.B.map star).map c.σ) = c.h * w * (E D y * K.B.map star).map c.σ := by
      rw [w392929, w210809 K hX, ← Matrix.mul_assoc (D.v132842 x), (v795964 K hX ch w109143).1]
    rw [← (v795964 K hy ch w109143).2.1, Matrix.map_mul (L := E D y * K.B.map star), Matrix.mul_assoc (D.v132842 x),
      ← Matrix.mul_assoc (c.h * w), ← Matrix.mul_assoc (D.v132842 x), this]
  · rintro _ (⟨j, rfl⟩ | ⟨a, rfl⟩)
    · exact ⟨(c1 j).1, (c2 j).1, val w368920 w247127 w187560 j, fun z => ⟨_, w132371 (σ := c.σ) (fun a => Subring.subset_closure (.inr ⟨a, rfl⟩))
        (fun j => Subring.subset_closure (.inl ⟨j, rfl⟩)) (R z j), (c1 j).2 z, (c2 j).2 z⟩⟩
    · exact ⟨analyticAt_const, analyticAt_const, rfl, fun z => ⟨0, zero_mem _, .of_forall fun _ => by simp [w269440],
        .of_forall fun _ => by simp [w269440]⟩⟩
  · show c.h * w * (G y).map c.σ = s ^ (k * m) • (c.h * G' x)
    rw [mul_assoc, w231367, Matrix.mul_smul]
  · refine (mul_pow _ _ _).trans ((congrArg (s ^ k * ·) w705478).trans ?_)
    simp only [← mul_pow, mul_comm s, inv_mul_cancel_right₀ s0]

end w581521.w240050.S
