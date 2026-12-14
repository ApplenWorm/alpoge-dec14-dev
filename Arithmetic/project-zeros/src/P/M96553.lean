module
public import P.M61790
public import P.M73815
public import P.M05742
public import P.M50049
public import P.M67075
public import P.M14013
public import P.M38963

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w816737
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} {r n : ℕ}

private theorem w002630 (x : ZMod (p ^ 1)) :
    w117678 p 0 x = ZMod.castHom (dvd_pow_self p one_ne_zero) (ZMod p) x := by
  have : NeZero (p ^ 1) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  unfold w117678
  rw [ZMod.castHom_apply, pow_zero, Nat.div_one, ZMod.cast_eq_val]

private theorem w473095 (a : Fin (r + 1) → ZMod (p ^ 1)) (e : w131897 → Fin (r + 1) → ZMod p) :
    w020511 0 a (fun α ω => ((e ω α).cast : ZMod (p ^ 1))) =
      fun ω => ∑ α, ZMod.castHom (dvd_pow_self p one_ne_zero) (ZMod p) (a α) * e ω α := by
  funext ω
  simp only [w020511, v957874, Function.comp_apply, w883580.Cone.w061780.w169457 le_rfl]
  simp only [w002630]

private theorem w701840 {e : w131897 → Fin (r + 1) → ZMod p} (he : w369767 e) :
    w369767 fun ω α => ((e ω α).cast : ZMod (p ^ 1)) := by
  have h : p ^ 1 ∣ p := by rw [pow_one]
  have w713276 : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine he.comp (w904530 ((ZMod.castHom h (ZMod (p ^ 1))).toAddMonoidHom.compLeft (Fin (r + 1))) ?_)
  intro q
  refine ⟨fun α => ((q α).val : ZMod p), ?_⟩
  funext α
  have : NeZero (p ^ 1) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  show ZMod.castHom h (ZMod (p ^ 1)) (((q α).val : ZMod p)) = q α
  rw [map_natCast, ZMod.natCast_zmod_val]

omit [Fact p.Prime] in
private theorem w296766 (f : ℝ → ℝ≥0) : w883580.v036057 p (w883580.v036057 p f) = w883580.v036057 p f := by
  unfold w883580.v036057
  rw [Set.indicator_indicator, Set.inter_self]

omit [W.IsDense] in
private theorem w418370 (S : w911996 D) (n : ℕ) (a : ℕ → ℝ → ℝ≥0) (E : w131897 → ZMod (p ^ n)) :
    w883580.w255659 S n (fun m => w883580.v036057 p (a m)) E = w883580.w255659 S n a E := by
  unfold w883580.w255659
  congr 1
  funext m
  congr 1
  funext μ
  unfold w883580.v036057
  by_cases h : μ ∈ w357961.w560388.v383305 p
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]
private theorem w778821 (S : w911996 D) {E : Fin (r + 1) → w131897 → ZMod (p ^ (0 + 1))} (hE : w369767 fun ω α => E α ω)
    (g : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ (0 + 1)))) (hg : IsUnit g)
    (γ : Fin (r + 1) → ℕ → ℝ → ℝ≥0) (hγ : ∀ α, w883580.w849085 1 (γ α)) :
    w080701.w623087 (w075987 W (0 + 1) E) (w381257 Finset.univ fun α => w883580.w255659 S 1 (γ α) (v957874 (g α) E))
      (w381257 Finset.univ fun α => D.w173384 (w883580.v036057 p (γ α 0)) (w020511 0 (g α) E)) := by
  have hp : 3 ≤ p := le_trans (by norm_num) S.w868376
  have hl : ∀ α, w369767 (v957874 (g α) E) := by
    intro α
    exact ((w834876 (E := fun α ω => v957874 (g α) E ω)).1 (w188164.w374796 hE hg)).1 α
  have hx : ∀ α, w080701.v050344 (v957874 (g α) E) (w883580.w255659 S 1 (γ α) (v957874 (g α) E)) := fun α =>
    w883580.Cone.w061780.w811294 S (hγ α) (hl α)
  have w752278 : ∀ α, w080701.w623087 (w532075 W (0 + 1) (v957874 (g α) E)) (w883580.w255659 S 1 (γ α) (v957874 (g α) E))
      (w901719 D (0 + 1) (fun i => w883580.v036057 p (γ α i)) (v957874 (g α) E)) := fun α =>
    w883580.Cone.w784825 S (hγ α) (hl α)
  have key := w667821 hE g hg (fun α i => w883580.v036057 p (γ α i)) (fun α i => w883580.Cone.w061780.w945975 (hγ α) i)
    (fun α => w883580.w255659 S 1 (γ α) (v957874 (g α) E)) hx w752278 hp
  simpa only [zero_add, Finset.range_one, w068635] using key

private theorem w889733 (S : w911996 D) {e : w131897 → Fin (r + 1) → ZMod p} (he : w369767 e) (a : w228079 r)
    (ha : ∀ α, w883580.w849085 1 (a α)) (w : v617641) :
    w080701.w623087 (w075987 W (0 + 1) fun α ω => ((e ω α).cast : ZMod (p ^ (0 + 1))))
      (w497057 S 1 a (fun ω α => ((e ω α).cast : ZMod (p ^ 1))) w) (w111431 D (fun i => a i 0) e w) := by
  have hE := w701840 (r := r) he
  cases w with
  | none =>
    have key := w778821 S hE 1 isUnit_one (a ∘ Fin.rev) (fun α => ha _)
    convert key using 2
    · simp only [w497057, w541456, w883580.Cone.v896483]
      congr 1
      funext α
      congr 1
      funext ω
      simp [v957874, Matrix.one_apply]
    · simp only [w111431]
      congr 1
      funext α
      congr 1
      rw [w473095]
      funext ω
      simp [Matrix.one_apply]
  | some u =>
    have hg : IsUnit (w846005 r ((u : ZMod (p ^ (0 + 1))))) :=
      (Matrix.isUnit_iff_isUnit_det _).2 (by rw [w507908]; exact isUnit_one)
    have key := w778821 S hE _ hg a ha
    convert key using 2
    · simp only [w497057, w085783, w883580.Cone.v896483]
      congr 1
    · simp only [w111431]
      congr 1
      funext α
      congr 1
      rw [w473095]
      funext ω
      simp only [w786356, Matrix.mulVec, dotProduct, w846005, map_mul, map_pow, map_natCast, map_intCast]

private def w047963 (p r : ℕ) (ω c : ℝ → ℝ≥0) : w228079 r :=
  fun i m => w883580.v036057 p (w820791 r (w883580.Cone.w398937 1 ω) (w883580.Cone.w398937 1 c) i m)

private theorem w076728 (S : w911996 D) (hW : w883580.w356041) {e : w131897 → Fin (r + 1) → ZMod p}
    (he : w369767 e) {Δ : Type} {Z' : w131897 → Δ} (w517611 : Indep e Z') (N : Finset (OnePoint (ZMod p)))
    (ω c : OnePoint (ZMod p) → ℝ → ℝ≥0) (hω : ∀ v, w485894 p (ω v)) (hc : ∀ v, w485894 p (c v))
    (ℓ : OnePoint (ZMod p) → v617641) (hℓ : ∀ v, (ℓ v).v500975 p = v) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, v050344 Z' (y v)) (s : OnePoint (ZMod p)) :
    w225675 (v812354 p N (fun v => w111431 D (w795364 r (ω v) (c v)) e (ℓ v) ⊞₂ y v) s) ^ 2 ≤
      w696661 p r N (fun v => w883580.Cone.w398937 1 (ω v)) (fun v => w883580.Cone.w398937 1 (c v)) 0 +
        w225675 (v812354 p N y s) ^ 2 := by
  set Z : w131897 → Fin (r + 1) → ZMod (p ^ 1) := fun ω α => ((e ω α).cast : ZMod (p ^ 1)) with w508491
  have w512847 : w369767 Z := w701840 he
  have w522437 : ∀ ω α, w117678 p 0 (Z ω α) = e ω α := fun ω α => w883580.Cone.w061780.w169457 le_rfl _
  have w518767 : Indep Z Z' := w517611.mono (fun ω ω' h => by simp only [w508491, h]) (fun _ _ h => h)
  have w743437 : MeasurableSet (w357961.w560388.v383305 p) := by rw [hW.1 p]; exact measurableSet_Ioo
  have hT : ∀ v, w192414 1 (w047963 p r (ω v) (c v)) := by
    intro v i
    obtain ⟨w333745, w352373, w489826⟩ := hω v
    obtain ⟨w171211, w708367, hBc⟩ := hc v
    refine ⟨fun m => ?_, ⟨r * w352373 + w708367, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
    · refine Measurable.indicator ?_ w743437
      unfold w820791 w883580.Cone.w398937
      split_ifs
      · exact (w333745.const_smul _).add w171211
      · exact (measurable_const.const_smul _).add measurable_const
    · unfold w047963 w883580.v036057
      by_cases h : μ ∈ w357961.w560388.v383305 p
      · rw [Set.indicator_of_mem h]
        have hμ : μ ∈ Set.Ico 1 (p : ℝ) := by
          rw [hW.1 p] at h
          exact ⟨h.1.le, h.2⟩
        have h1 : ω v μ ≤ w352373 := w489826 ⟨μ, hμ, rfl⟩
        have h2 : c v μ ≤ w708367 := hBc ⟨μ, hμ, rfl⟩
        unfold w820791 w883580.Cone.w398937
        split_ifs
        · rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
          have hri : ((r - (i : ℕ) : ℕ) : ℝ≥0) ≤ r := by exact_mod_cast Nat.sub_le r i
          exact add_le_add (mul_le_mul hri h1 (by positivity) (by positivity)) h2
        · simp
      · rw [Set.indicator_of_notMem h]
        positivity
    · unfold w047963 w883580.v036057 w820791 w883580.Cone.w398937
      simp
    · unfold w047963 w883580.v036057 w820791 w883580.Cone.w398937
      have : ¬ m < 1 := by omega
      simp [this]
  have w434411 : ∀ v, w497057 S 1 (w820791 r (w883580.Cone.w398937 1 (ω v)) (w883580.Cone.w398937 1 (c v))) Z (ℓ v) =
      w497057 S 1 (w047963 p r (ω v) (c v)) Z (ℓ v) := by
    intro v
    cases ℓ v with
    | none =>
      simp only [w497057, w541456, w883580.Cone.v896483, Function.comp_apply]
      congr 1
      funext α
      exact (w418370 S 1 _ _).symm
    | some u =>
      simp only [w497057, w085783, w883580.Cone.v896483]
      congr 1
      funext α
      exact (w418370 S 1 _ _).symm
  have w789783 : ∀ v, w111431 D (w795364 r (ω v) (c v)) e (ℓ v) =
      w111431 D (fun i => w047963 p r (ω v) (c v) i 0) e (ℓ v) := by
    intro v
    have w908846 : ∀ i, w047963 p r (ω v) (c v) i 0 = w883580.v036057 p (w795364 r (ω v) (c v) i) := by
      intro i
      simp [w047963, w820791, w795364, w883580.Cone.w398937]
    cases ℓ v with
    | none => simp only [w111431, w908846, w296766]
    | some u => simp only [w111431, w908846, w296766]
  have w960514 : w369767 fun ω (α : Fin (r + 1)) => (fun α ω => Z ω α) α ω := w512847
  obtain ⟨B, hB, w182151⟩ := w369767.w503276 w960514 w518767
  obtain ⟨w264715, w339905, -, -, hoff, w430034⟩ := w697326 (W := W) w960514 hB
  have hfd : ∀ x : W.M.F, v050344 e x → w560912.w746031 (w075987 W 1 fun α ω => Z ω α) w264715 x := by
    intro x hx
    refine w430034 0 Nat.one_pos _ (hx.mono ?_)
    intro ω ω' h
    funext α
    have := congrFun h α
    simpa only [w522437] using this
  have w158643 : ∀ v, w560912.w746031 (w075987 W 1 fun α ω => Z ω α) w264715 (w497057 S 1 (w047963 p r (ω v) (c v)) Z (ℓ v)) := by
    intro v
    refine hfd _ ((w119199 S (hT v) w512847 (ℓ v)).mono ?_)
    intro ω ω' h
    simp only [w508491, h]
  have w028350 : ∀ v ∈ N, w560912.w746031 (w075987 W 1 fun α ω => Z ω α) w264715
      (w497057 S 1 (w047963 p r (ω v) (c v)) Z (ℓ v) ⊞₂ y v) := fun v w573381 =>
    w339905.w867545 (w158643 v) (hoff _ ((hy v w573381).v187697 w182151))
  have w752278 : ∀ v ∈ N, w080701.w623087 (w075987 W 1 fun α ω => Z ω α)
      (w111431 D (fun i => w047963 p r (ω v) (c v) i 0) e (ℓ v) ⊞₂ y v)
      (w497057 S 1 (w047963 p r (ω v) (c v)) Z (ℓ v) ⊞₂ y v) := by
    intro v w573381
    have hfb := w014689 (D := D) he (γ := fun i => w047963 p r (ω v) (c v) i 0)
      (fun i => by
        obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := hT v i
        exact ⟨hm 0, ⟨B, by rintro _ ⟨μ, -, rfl⟩; exact hB 0 μ⟩⟩) (ℓ v)
    refine (w885876 w339905 (w158643 v) (hoff _ ((hy v w573381).v187697 w182151))
      (w352282.w773520 (w889733 S he _ (hT v) (ℓ v))) (w352282.w269777 _ _)).2 ?_
    rw [w145035 w518767 (w328026 S (hT v) w512847 (ℓ v)) (w119199 S (hT v) w512847 (ℓ v)) (hy v w573381),
      w145035 w517611 hfb.1 hfb.2 (hy v w573381)]
  have h1 := (w690612 w339905 N w028350 w752278 s).1
  have h2 := w184213 S hW w512847 w518767 N ω c hω hc ℓ hℓ hy s
  simp only [← w434411] at h1
  simp only [w789783]
  exact (pow_le_pow_left₀ (w603083 _) h1 2).trans h2


theorem w327159 (hW : w883580.w356041) (S : w911996 D) {e : w131897 → Fin (r + 1) → ZMod p} (he : w369767 e)
    {Δ : Type} {Z' : w131897 → Δ} (w517611 : Indep e Z') (N : Finset (OnePoint (ZMod p)))
    (ω c : OnePoint (ZMod p) → ℝ → ℝ≥0) (hω : ∀ v, w485894 p (ω v)) (hc : ∀ v, w485894 p (c v))
    (ℓ : OnePoint (ZMod p) → v617641) (hℓ : ∀ v, (ℓ v).v500975 p = v) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, v050344 Z' (y v)) (s : OnePoint (ZMod p)) :
    w225675 (v812354 p N (fun v => w111431 D (w795364 r (ω v) (c v)) e (ℓ v) ⊞₂ y v) s) ^ 2 ≤
      w696661 p r N (fun v => w883580.Cone.w398937 1 (ω v)) (fun v => w883580.Cone.w398937 1 (c v)) 0 +
        w225675 (v812354 p N y s) ^ 2 :=
  w076728 S hW he w517611 N ω c hω hc ℓ hℓ hy s

end w920300.w047857.w816737
