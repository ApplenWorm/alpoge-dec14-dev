import P.M39151
import P.M78169
import P.M66465
import P.M00724
import P.M32929

set_option autoImplicit false
noncomputable section
namespace w175273.A
open Matrix Complex w581521 Filter Topology Metric
open w810138.w468798 (w612121 sym w074208 w906474 w069117 v017302 w927159 w990159 w624951)
open w228282.w468798 (w283547 w035300)
open w581521.v783488 (w207321 w027251)
variable {g : w207321} {p q κ : Type} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] [Fintype κ]

def v648556 (R : w027251 g p) (R' : w027251 g q) : w027251 g (p ⊕ q) where
  ρ := ⟨⟨fun γ => fromBlocks (R.ρ γ) 0 0 (R'.ρ γ), by simp⟩, fun γ δ => by simp [fromBlocks_multiply]⟩
  K v := fromBlocks (R.K v) 0 0 (R'.K v)
  H v := fromBlocks (R.H v) 0 0 (R'.H v)
  w464246 := ⟨w470354 R.w464246.1 R'.w464246.1, w470354 R.w464246.2 R'.w464246.2⟩
  pos v w573381 := ⟨by
    have h1 := (R.pos v w573381).1
    have h2 := (R'.pos v w573381).1
    refine posDef_iff_dotProduct_mulVec.2 ⟨IsHermitian.fromBlocks h1.1 (by simp) h2.1, fun x hx => ?_⟩
    rw [← Sum.elim_comp_inl_inr x] at hx ⊢
    simp only [star_trivial, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero, zero_add,
      sumElim_dotProduct_sumElim]
    by_cases h : x ∘ Sum.inl = 0
    · exact add_pos_of_nonneg_of_pos (h1.posSemidef.dotProduct_mulVec_nonneg _)
        (h2.dotProduct_mulVec_pos fun h' => hx (by rw [h, show x ∘ Sum.inr = 0 from h', Sum.elim_zero_zero]))
    · exact add_pos_of_pos_of_nonneg (h1.dotProduct_mulVec_pos h) (h2.posSemidef.dotProduct_mulVec_nonneg _),
    fun w => by rw [w055157, w055157, w687994, (R.pos v w573381).2, (R'.pos v w573381).2]⟩
  inv γ v w573381 := by
    rw [← R.inv γ v w573381, ← R'.inv γ v w573381]
    simp [w283547, fromBlocks_map, fromBlocks_transpose, fromBlocks_multiply]
  w609506 β h h' := by
    obtain ⟨C, c, h1⟩ := R.w609506 β h h'
    obtain ⟨C', c', h2⟩ := R'.w609506 β h h'
    refine ⟨|C| + |C'|, c + c', fun u hu => ?_⟩
    have k := v783488.w216463.w156874 hu
    have w450000 : (0 : ℝ) ≤ w927159 u := zero_le_one.trans k
    have w456038 : C * w927159 u ^ c ≤ (|C| + |C'|) * w927159 u ^ (c + c') := mul_le_mul ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
      (pow_le_pow_right₀ k (Nat.le_add_right _ _)) (by positivity) (by positivity)
    have w475049 : C' * w927159 u ^ c' ≤ (|C| + |C'|) * w927159 u ^ (c + c') := mul_le_mul ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))
      (pow_le_pow_right₀ k (Nat.le_add_left _ _)) (by positivity) (by positivity)
    have w303567 : |(0 : ℝ)| ≤ (|C| + |C'|) * w927159 u ^ (c + c') := abs_zero.trans_le (by positivity)
    rw [inv_eq_left_inv ((w687994 (R.H (β u))⁻¹ _ (R'.H (β u))⁻¹ _).trans (by
      rw [nonsing_inv_mul _ (R.pos _ (h' hu)).1.det_pos.ne'.isUnit, nonsing_inv_mul _ (R'.pos _ (h' hu)).1.det_pos.ne'.isUnit,
        fromBlocks_one]))]
    rintro (i | i) (l | l)
    exacts [(h1 u hu i l).imp (·.trans w456038) (·.trans w456038), ⟨w303567, w303567⟩, ⟨w303567, w303567⟩, (h2 u hu i l).imp (·.trans w475049) (·.trans w475049)]

def w275348 (ρ : v783488.w467740 g →* Matrix p p ℤ) (φ : κ → v783488.w612121 g) {s : Set (κ → ℂ)} (K H : (κ → ℂ) → Matrix p p ℝ)
    (m : ∀ v ∈ g.X, v ∘ φ ∈ s) (w464246 : w906474 ℝ K s ∧ w906474 ℝ H s) (pos : ∀ v ∈ s, (H v).PosDef ∧ ∀ w, w069117 ℝ H v w = H v * w069117 ℝ K v (I • w))
    (inv : ∀ γ, ∀ v ∈ g.X, (w283547 (ρ γ))ᵀ * H (v783488.w177209 γ v ∘ φ) * w283547 (ρ γ) = H (v ∘ φ))
    (w609506 : ∀ β, AnalyticOnNhd ℂ β v017302 → Set.MapsTo β v017302 s → ∃ (C : ℝ) (c : ℕ), ∀ u ∈ v017302, ∀ i j,
      |H (β u) i j| ≤ C * w927159 u ^ c ∧ |(H (β u))⁻¹ i j| ≤ C * w927159 u ^ c) : w027251 g p :=
  have a : ∀ {F : (κ → ℂ) → Matrix p p ℝ}, w906474 ℝ F s → w906474 ℝ (fun v => F (v ∘ φ)) g.X ∧
      ∀ v ∈ g.X, ∀ w, w069117 ℝ (fun v => F (v ∘ φ)) v w = w069117 ℝ F (v ∘ φ) (w ∘ φ) := fun h =>
    ⟨fun i j v w573381 => AnalyticAt.comp (f := fun y : v783488.w541248 g => y ∘ φ) (h i j _ (m v w573381)) (((w258383 φ).restrictScalars ℝ).analyticAt v),
      fun v w573381 w => Matrix.ext fun i j => congrArg (· w)
        ((h i j _ (m v w573381)).differentiableAt.hasFDerivAt.comp v ((w258383 φ).restrictScalars ℝ).hasFDerivAt).fderiv⟩
  ⟨ρ, fun v => K (v ∘ φ), fun v => H (v ∘ φ), ⟨(a w464246.1).1, (a w464246.2).1⟩, fun v w573381 => ⟨(pos _ (m v w573381)).1, fun w => by
    rw [(a w464246.1).2 v w573381, (a w464246.2).2 v w573381, (pos _ (m v w573381)).2]; rfl⟩, inv,
    fun β h h' => w609506 _ (fun u hu => (w128548 φ _).comp (h u hu)) fun u hu => m _ (h' hu)⟩

theorem w389500 (a : w481439) (x : w037870) (j : w961230) {g r L M : ℕ} {B : w892357 g} (G : w551701 B r L M) :
    ∃ R : w027251 G.w281695 ((w810138.w613553 g ⊕ Fin B.D.n) ⊕ Unit), (∀ γ, R.ρ γ = fromBlocks (fromBlocks (w228282.w769232 γ.1.1.1) 0 0 γ.2.1.1) 0 0 1) ∧
      (∀ v, R.K v = fromBlocks (fromBlocks (w810138.w040329 (w228282.v918804 (G.v749107 v).1)) 0 0 ((2 : ℝ) • ad B.D.L ℝ (G.v749107 v).2)) 0 0 0) ∧
      ∀ γ, ∀ v ∈ G.w281695.X, R.K (v783488.w177209 γ v) = w283547 (R.ρ γ) * R.K v * w283547 (R.ρ γ⁻¹) := by
  obtain ⟨π, hπ⟩ := w304344 a j g r L
  obtain ⟨a₂, ρ₂, w418446, w193074, w583643, h₁, h₂⟩ := w010760 G.c M
  obtain ⟨R₂, r1, r2⟩ := v783488.w391336.w088828 w810138.w468798.w578552 x.w480093 B.D G.c M a₂ ρ₂ w418446 w193074 h₁ h₂ w583643
  obtain ⟨R₁, s1, s2, w624511⟩ := (j.w573381 g).1
  let φ : w612121 g → v783488.w612121 G.w281695 := fun p => .inl (w810138.w468798.v498322 (Fin.castAdd r p.1.1) (Fin.castAdd r p.1.2))
  have e0 : ∀ v : v783488.w541248 G.w281695, v ∘ φ = w074208 (w228282.v918804 (sym (v ∘ .inl))) := fun v => funext fun p => (w810138.w468798.w740389 (v ∘ .inl) _ _).symm
  have e1 : ∀ v : v783488.w541248 G.w281695, sym (v ∘ φ) = w228282.v918804 (sym (v ∘ .inl)) := fun v =>
    (congrArg sym (e0 v)).trans (w810138.w468798.w809892 (congrArg w228282.v918804 (w810138.w468798.w620206 (v ∘ .inl))))
  have m : ∀ v ∈ G.w281695.X, v ∘ φ ∈ w624951 g := fun v h => (congrArg (· ∈ w810138.w499241 g) (e1 v)).mpr h.1.2
  have e2 : ∀ γ, ∀ v ∈ G.w281695.X, v783488.w177209 γ v ∘ φ = w810138.w468798.w177209 (π γ.1) (v ∘ φ) := fun γ v h => by
    rw [e0, w411693 G γ h, w810138.w468798.w177209, w810138.w468798.w177209, e1]
    exact congrArg w074208 ((hπ γ.1).2 _ h.1).2.2
  have w694113 := fun γ v h => (congrArg (· ∘ Sum.inr) (w411693 G γ (v := v) h)).trans
    ((v783488.w300216 (g := ⟨_, _, _, _, a₂, ρ₂, w418446, w193074, _, G.c.op.1, h₁, h₂⟩) γ.2 h.2).trans (w583643.1 _ _).1).symm
  refine ⟨v648556 (v648556 (w275348 (R₁.ρ.comp (π.comp (.fst _ _))) φ w990159 w035300 m ⟨(j.w030712 g).2.1, fun i l =>
    (((w810138.w468798.w578552 ℝ _ _).1 _ _ _ _ _ (v783488.w216463.w651103 _) (j.w030712 g).2.1).1 i l).neg⟩
    (fun v h => ⟨w624511 v ▸ R₁.pos v h, fun w => by simpa only [s2, w624511] using R₁.w107538 v h w⟩)
    (fun γ v h => by rw [e2 γ v h, ← w624511, ← w624511]; exact R₁.inv _ _ (m v h)) fun β h h' => ?_)
    (w275348 (R₂.ρ.comp (.snd _ _)) .inr R₂.K R₂.H (fun _ h => h.2) R₂.w464246 R₂.pos
      (fun γ v h => by rw [w694113 γ v h]; exact R₂.inv _ _ h.2) R₂.w609506)) (v783488.w216463.triv _ _), fun γ => ?_, fun v => ?_, fun γ v h => ?_⟩
  · obtain ⟨C, hC⟩ := j.w537604 g β h h'
    refine ⟨C, 1, fun u hu => ?_⟩
    have b := (hC u hu).2
    rw [pow_one, inv_eq_right_inv (B := -(w990159 (β u) * J (Fin g) ℝ)) (by
      rw [w035300, neg_mul_neg, mul_assoc, ← mul_assoc (w990159 _), show w990159 (β u) * w990159 (β u) = -1 from (j.w630743 g _ (h' hu)).2.1.1, neg_one_mul,
        mul_neg, J_squared, neg_neg]), w035300, ← fromBlocks_toBlocks (w990159 (β u))]
    rintro (i | i) (l | l) <;> simp [J, fromBlocks_multiply, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂, b]
  · show fromBlocks (fromBlocks (R₁.ρ (π γ.1)) 0 0 (R₂.ρ γ.2)) 0 0 1 = _
    rw [s1, r1, (hπ _).1]
    rfl
  · show fromBlocks (fromBlocks (w810138.w040329 (sym (v ∘ φ))) 0 0 (R₂.K (v ∘ .inr))) 0 0 0 = _
    rw [e1, r2]
    rfl
  · show fromBlocks (fromBlocks (w990159 (v783488.w177209 γ v ∘ φ)) 0 0 (R₂.K (v783488.w177209 γ v ∘ .inr))) 0 0 0 = w283547 (fromBlocks (fromBlocks (R₁.ρ (π γ.1)) 0 0 (R₂.ρ γ.2)) 0 0 1) *
      fromBlocks (fromBlocks (w990159 (v ∘ φ)) 0 0 (R₂.K (v ∘ .inr))) 0 0 0 * w283547 (fromBlocks (fromBlocks (R₁.ρ (π γ.1⁻¹)) 0 0 (R₂.ρ γ.2⁻¹)) 0 0 1)
    have w109143 := v783488.w851393.w206181 γ.2.2
    rw [e2 γ v h, ((j.w030712 g).2.2 _).2 _ (m v h), w411693 G γ h, s1, s1, r1, r1, r2, r2, map_inv, Sum.elim_comp_inr,
      (G.c.bij.2 _ (v783488.w851393.w893910 w109143 (G.c.bij.1 _ h.2).1)).2.1, v089970, w581521.L.w490301 w109143]
    simp only [w283547, fromBlocks_map, Matrix.map_zero _ Int.cast_zero, w687994, mul_smul_comm, smul_mul_assoc, mul_zero, zero_mul]
    rfl

theorem w813680 (a : w481439) (x : w037870) (j : w961230) : w563077 := fun _ => ⟨1, one_pos, fun _ _ _ _ _ _ G _ _ _ =>
  (w389500 a x j G).imp fun _ h => ⟨h.1, h.2.1⟩⟩
end w175273.A
