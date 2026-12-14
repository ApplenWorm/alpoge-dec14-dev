import P.M48650
import P.M54660
import P.M73286
import P.M38864
import P.M54694

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w810138.v028199.D

noncomputable section

open Filter Topology w211692.F w211692.w026710 w211692.w026710.w371656 w211692.w026710.w125321

def w426494 (M : v827334) (m : ℕ) (p : Fin M.K → ℂ) : Prop :=
  ∃ d₀ : M.ι → ℤ, M.w161820 m d₀ p ∧ w810138.v028199.Germ (M.w287700 m) d₀ p

def w167928 (M : v827334) (S : v623521 M.K 0) (g : w282877 M) : Prop :=
  w662836 S (fun m x => M.w161820 m (g m x) x.1 ∧ ¬ w426494 M m x.1)

structure w377371 (M : v827334) : Prop where
  w779143 : ∀ (m : ℕ) (d : M.ι → ℂ) (ζ : Fin M.K → ℂ), M.w287700 m d ζ →
    ∀ l : M.L, MvPolynomial.eval d (M.R l m ζ) = 0
  swap : ∀ (m : ℕ) (d d' : M.ι → ℤ) (ζ ζ' : Fin M.K → ℂ), M.w161820 m d ζ → M.w161820 m d' ζ' →
    (∀ l : M.L, MvPolynomial.eval (w519884 d') (M.R l m ζ) = 0) → M.w161820 m d' ζ

structure w766615 {M : v827334} (w196953 : v514832 M) (T : ℕ → ℝ) (S : v623521 M.K 0) (g : w282877 M)
    (Λ : Submodule ℚ (Fin M.K → ℚ)) (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) : Prop where
  inj : ∀ m, Set.InjOn (w196953.emb m) (S m : Set (X M.K 0))
  base : Base T (w196953.w715144 S)
  w261823 : ∀ i, w670009 T (w196953.w715144 S) (w196953.f i)
  w206765 : ∀ i, w662836 (w196953.w715144 S) (fun m x => w196953.f i m x = 0)
  w674636 : ∀ e, ∃ i, ∀ m x, w196953.f i m x = MvPolynomial.eval (w196953.w334975 m x) (Pm e m)
  w281465 : ∀ m, ∀ x ∈ S m, w196953.w334975 m (w196953.emb m x) = w519884 (g m x)
  w782393 : ∀ m, ∀ x ∈ S m, w196953.zeta m (w196953.emb m x) = x.1
  w298176 : Function.Injective w196953.eg
  w254282 : ∀ m x (e : M.ι), w196953.w334975 m x e = (w196953.w586492 m e : ℂ) + ((T m : ℝ) : ℂ) * x.1 (w196953.eg e)
  w232487 : ∃ C : ℝ, ∀ᶠ m in w947202, ∃ (w065344 : Fin M.K → ℂ) (w061356 : X w196953.w417231 w196953.ℓ →ₗ[ℂ] (Fin M.K → ℂ)),
    (∀ x, w196953.zeta m x = w065344 + w061356 x) ∧ ∀ x, ‖w061356 x‖ ≤ T m ^ C * ‖x‖
  w689330 : ∀ m x, x.2 = fun i => ∑ j, ((w196953.w271790 i j : ℚ) : ℂ) * w196953.zeta m x j
  w888895 : w196953.ℓ + Module.finrank ℚ Λ = M.K
  w826657 : ∀ κ : Fin w196953.ℓ → ℚ, κ ≠ 0 → (∑ i, κ i • w196953.w271790 i) ∉ Λ
  w834649 : w196953.w342662 ≤ w196953.ℓ
  w482009 : ∀ᶠ m in w947202, ∀ x ∈ w196953.w715144 S m, ∀ x' ∈ w196953.w715144 S m, w196953.h m x = w196953.h m x'
  encode : ∀ᶠ m in w947202, ∀ x₀ ∈ w196953.w715144 S m, ∀ᶠ x in 𝓝 x₀, (∀ i, w196953.f i m x = 0) →
    w196953.h m x = w196953.h m x₀ → M.w287700 m (w196953.w334975 m x) (w196953.zeta m x)
  w199536 : ∀ᶠ m in w947202, ∀ x₀ ∈ w196953.w715144 S m, ∀ᶠ x in 𝓝 x₀, (∀ i, w196953.f i m x = 0) →
    w196953.h m x = w196953.h m x₀ → w196953.w334975 m x = w196953.w334975 m x₀ → w196953.zeta m x = w196953.zeta m x₀ → x = x₀

def w662694 (M : v827334) (T : ℕ → ℝ) : Prop :=
  ∀ (S : v623521 M.K 0) (g : w282877 M), w211692.GL.w355979 T → w167928 M S g → w524132 T S → w211692.GL.w486910 T S →
    ∀ (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (δ : ℕ), (∀ e m, (Pm e m).totalDegree ≤ δ) →
    (∀ e, w662836 S (fun m x => MvPolynomial.eval (w519884 (g m x)) (Pm e m) = 0)) →
    ∃ (S' : v623521 M.K 0) (w196953 : v514832 M), w538744 S' S ∧ w524132 T S' ∧ w766615 w196953 T S' g (w211692.GL.Loc T S) Pm

def w879621 : Prop :=
  ∀ (M : v827334) (T : ℕ → ℝ) (S : v623521 M.K 0) (g : w282877 M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (w196953 : v514832 M),
    w211692.GL.w355979 T → w766615 w196953 T S g Λ Pm →
    (w524132 T S → w524132 T (w196953.w715144 S)) ∧
    (∀ (k : ℕ) (w759249 : Fin k → M.ι), w662836 (w196953.w715144 S) (w568793 T (w196953.eg ∘ w759249))) ∧
    ∀ S' : v623521 w196953.w417231 w196953.ℓ, w538744 S' (w196953.w715144 S) → w524132 T S' →
      w538744 (w196953.pull S S') S ∧ w524132 T (w196953.pull S S')

def w561667 : Prop :=
  ∀ (M : v827334) (T : ℕ → ℝ) (S : v623521 M.K 0) (g : w282877 M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (w196953 : v514832 M),
    w211692.GL.w355979 T → w766615 w196953 T S g Λ Pm → ∀ S' : v623521 w196953.w417231 w196953.ℓ, w538744 S' (w196953.w715144 S) → w164883 T S' →
      ∃ v : Fin M.K → ℚ, v ∉ Λ ∧ v ∈ w211692.GL.Loc T (w196953.pull S S')

def w803185 : Prop :=
  ∀ (M : v827334) (T : ℕ → ℝ) (S : v623521 M.K 0) (g : w282877 M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (w196953 : v514832 M),
    w211692.GL.w355979 T → w766615 w196953 T S g Λ Pm → ∀ (k : ℕ) (w759249 : Fin k → M.ι), Function.Injective w759249 →
    ∀ S' : v623521 w196953.w417231 w196953.ℓ, w538744 S' (w196953.w715144 S) →
    (∃ Dg : ℕ, ∀ᶠ m in w947202, ∃ G : MvPolynomial (Fin k) ℂ, G ≠ 0 ∧ G.totalDegree ≤ Dg ∧
      ∀ x ∈ S' m, MvPolynomial.eval (fun i => x.1 (w196953.eg (w759249 i))) G = 0) →
    w523437 (w196953.pull S S') g (Finset.univ.image w759249)

def w172155 : Prop :=
  ∀ (M : v827334) (T : ℕ → ℝ) (S : v623521 M.K 0) (g : w282877 M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (w196953 : v514832 M), w766615 w196953 T S g Λ Pm →
    ∀ᶠ m in w947202, ∀ x ∈ S m, M.w161820 m (g m x) x.1 → ∀ y : ℂ → X w196953.w417231 w196953.ℓ, AnalyticAt ℂ y 0 → y 0 = w196953.emb m x →
      (∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, w196953.f i m (y s) = 0) ∧ w196953.h m (y s) = w196953.h m (w196953.emb m x)) →
      ¬ (∀ᶠ s in 𝓝 (0 : ℂ), w196953.zeta m (y s) = x.1) →
      (∀ e e' : M.ι, ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ),
        MvPolynomial.eval ![w196953.w334975 m (y s) e, w196953.w334975 m (y s) e'] H = 0) →
      w426494 M m x.1

def w907947 : Prop :=
  w172155 → ∀ (M : v827334) (T : ℕ → ℝ) (S : v623521 M.K 0) (g : w282877 M) (Λ : Submodule ℚ (Fin M.K → ℚ))
    (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (w196953 : v514832 M) (k : ℕ) (w759249 : Fin k → M.ι),
    w211692.GL.w355979 T → w167928 M S g → w766615 w196953 T S g Λ Pm → w448496 S g Pm (Finset.univ.image w759249) →
    ∀ S' : v623521 w196953.w417231 w196953.ℓ, w538744 S' (w196953.w715144 S) → w524132 T S' →
      w662836 S' (w211692.GL.w293371 w196953.f w196953.h (w196953.eg ∘ w759249)) → False

def w127170 : Prop :=
  w211692.B.w468327 → w172155 → w459733 → ∀ (M : v827334) (T : ℕ → ℝ) (S : v623521 M.K 0) (g : w282877 M)
    (Λ : Submodule ℚ (Fin M.K → ℚ)) (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (w196953 : v514832 M) (k : ℕ)
    (w759249 : Fin k → M.ι) (δ : ℕ), w377371 M → 1 ≤ k → Function.Injective w759249 → w211692.GL.w355979 T →
    w167928 M S g → w766615 w196953 T S g Λ Pm → w448496 S g Pm (Finset.univ.image w759249) → 1 ≤ δ →
    (∀ e m, (Pm e m).totalDegree ≤ δ) →
    ∀ S' : v623521 w196953.w417231 w196953.ℓ, w538744 S' (w196953.w715144 S) → w524132 T S' →
      w662836 S' (w211692.GL.w713806 w196953.f w196953.h (w196953.eg ∘ w759249)) →
      ∃ (S'' : v623521 M.K 0) (g' : w282877 M), w538744 S'' (w196953.pull S S') ∧ w524132 T S'' ∧
        w167928 M S'' g' ∧ w484076 S'' g'

def w215857 : Prop :=
  w459733 → ∀ (M : v827334) (T : ℕ → ℝ) (S : v623521 M.K 0) (g : w282877 M) (k : ℕ) (w847787 : Finset M.ι),
    w211692.GL.w355979 T → w167928 M S g → w524132 T S → w956560 S g k → w847787.card = k →
    ∃ S' : v623521 M.K 0, w538744 S' S ∧ w524132 T S' ∧ (w523437 S' g w847787 ∨
      ∃ (Pm : M.ι → ℕ → MvPolynomial M.ι ℂ) (δ : ℕ), 1 ≤ δ ∧
        (∀ e m, (Pm e m).totalDegree ≤ δ) ∧
        (∀ e, w662836 S' (fun m x => MvPolynomial.eval (w519884 (g m x)) (Pm e m) = 0)) ∧
        w448496 S' g Pm w847787)

section frame

variable {M : v827334} {T : ℕ → ℝ} {S : v623521 M.K 0} {g : w282877 M}
  {Λ : Submodule ℚ (Fin M.K → ℚ)} {Pm : M.ι → ℕ → MvPolynomial M.ι ℂ} {w196953 : v514832 M}

theorem w292615 (hF : w766615 w196953 T S g Λ Pm) (m : ℕ) : (w196953.w715144 S m).card = (S m).card := by
  classical
  unfold v514832.w715144
  convert Finset.card_image_of_injOn (hF.inj m)

theorem w622255 (hF : w766615 w196953 T S g Λ Pm) {m : ℕ} {x : X M.K 0} (hx : x ∈ S m) (e : M.ι) :
    w519884 (g m x) e = (w196953.w586492 m e : ℂ) + ((T m : ℝ) : ℂ) * (w196953.emb m x).1 (w196953.eg e) := by
  rw [← hF.w281465 m x hx]
  exact hF.w254282 m _ e

theorem w675889 (hF : w766615 w196953 T S g Λ Pm) {m : ℕ} {x : X M.K 0} (hx : x ∈ S m) (i : Fin w196953.ℓ) :
    (w196953.emb m x).2 i = ∑ j, ((w196953.w271790 i j : ℚ) : ℂ) * x.1 j := by
  rw [hF.w689330 m (w196953.emb m x), hF.w782393 m x hx]

end frame

theorem w185772 : w879621 := by
  intro M T S g Λ Pm w196953 hT hF
  refine ⟨fun hB => ?_, fun k w759249 => ?_, fun S' hS' hB' =>
    ⟨fun m x hx => (w661484.mp hx).1, ?_⟩⟩
  · obtain ⟨η, hη, h⟩ := hB
    refine ⟨η, hη, h.mono fun m hm => ?_⟩
    rw [w292615 hF m]
    exact hm
  · refine Filter.Eventually.of_forall fun m y hy => ?_
    obtain ⟨x, hx, rfl⟩ := w477321.mp hy
    intro i
    refine ⟨g m x (w759249 i) - w196953.w586492 m (w759249 i), ?_⟩
    have h1 := w622255 hF hx (w759249 i)
    have h2 : w519884 (g m x) (w759249 i) = ((g m x (w759249 i) : ℤ) : ℂ) := rfl
    rw [h2] at h1
    simp only [Function.comp_apply]
    push_cast
    linear_combination -h1
  · obtain ⟨η, hη, h⟩ := hB'
    refine ⟨η, hη, h.mono fun m hm => hm.trans ?_⟩
    exact_mod_cast w639269 hS' m

theorem w954991 : w561667 := by
  intro M T S g Λ Pm w196953 hT hF S' hS' hW
  obtain ⟨κ, hκ, hw⟩ := hW
  refine ⟨∑ i, κ i • w196953.w271790 i, hF.w826657 κ hκ, ?_⟩
  rw [w473103]
  intro η hη
  refine ⟨4 / η ^ 2, ?_⟩
  filter_upwards [hw] with m hm
  obtain ⟨c, hc⟩ := hm
  refine ⟨c, fun x hx => ?_⟩
  obtain ⟨hxS, w051468⟩ := w661484.mp hx
  have e1 : (∑ i, ((κ i : ℚ) : ℂ) * (w196953.emb m x).2 i) =
      ∑ j, (((∑ i, κ i • w196953.w271790 i) j : ℚ) : ℂ) * x.1 j := by
    simp only [w675889 hF hxS, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h3 := hc _ w051468
  rw [e1, w788157] at h3
  exact h3.trans (w134506 (hT.2 m) hη)

theorem w080237 : w803185 := by
  intro M T S g Λ Pm w196953 hT hF k w759249 w513829 S' hS' hrel
  obtain ⟨Dg, hG⟩ := hrel
  refine ⟨Dg, ?_⟩
  filter_upwards [hG] with m hm
  obtain ⟨G, w736210, w779249, w137131⟩ := hm
  have hTm : ((T m : ℝ) : ℂ) ≠ 0 := by
    have h1 := hT.2 m
    exact_mod_cast (by linarith : T m ≠ 0)
  let σ : Fin k → MvPolynomial M.ι ℂ := fun i =>
    (MvPolynomial.X (w759249 i) - MvPolynomial.C ((w196953.w586492 m (w759249 i) : ℤ) : ℂ)) *
      MvPolynomial.C (((T m : ℝ) : ℂ)⁻¹)
  have hσ : ∀ (a : M.ι → ℂ) (i : Fin k),
      MvPolynomial.eval a (σ i) = (a (w759249 i) - ((w196953.w586492 m (w759249 i) : ℤ) : ℂ)) * ((T m : ℝ) : ℂ)⁻¹ := by
    intro a i
    simp only [σ, map_mul, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
  have hcan : ∀ (u y : ℂ), (u + ((T m : ℝ) : ℂ) * y - u) * ((T m : ℝ) : ℂ)⁻¹ = y := by
    intro u y
    rw [add_sub_cancel_left, mul_comm, ← mul_assoc, inv_mul_cancel₀ hTm, one_mul]
  refine ⟨MvPolynomial.bind₁ σ G, ?_, ?_, ?_, ?_⟩
  · intro h0
    apply w736210
    apply MvPolynomial.funext
    intro b
    have h1 := congrArg (MvPolynomial.eval (Function.extend w759249
      (fun i => ((w196953.w586492 m (w759249 i) : ℤ) : ℂ) + ((T m : ℝ) : ℂ) * b i) 0)) h0
    rw [w384501, map_zero] at h1
    rw [map_zero, ← h1]
    refine congrArg (fun a => MvPolynomial.eval a G) (funext fun i => ?_)
    rw [hσ, w513829.extend_apply, hcan]
  · intro v w573381
    have h1 := MvPolynomial.vars_bind₁ σ G w573381
    rw [Finset.mem_biUnion] at h1
    obtain ⟨i, -, hi⟩ := h1
    have h2 := w462536 (w759249 i) _ _ hi
    rw [Finset.mem_singleton] at h2
    rw [h2]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  · exact (w028734 σ (fun i => w490909 _ _ _) G).trans w779249
  · intro x hx
    obtain ⟨hxS, w051468⟩ := w661484.mp hx
    rw [w384501, ← w137131 _ w051468]
    refine congrArg (fun a => MvPolynomial.eval a G) (funext fun i => ?_)
    rw [hσ, w622255 hF hxS, hcan]

theorem w245799 : w172155 := by
  intro M T S g Λ Pm w196953 hF
  obtain ⟨C, hz⟩ := hF.w232487
  filter_upwards [hF.encode, hz] with m w262127 w172296
  obtain ⟨w065344, w061356, hζ, -⟩ := w172296
  intro x hx hgd y hy hy0 w000881 hnc hH
  have hx' : w196953.emb m x ∈ w196953.w715144 S m := Finset.mem_image_of_mem _ hx
  have ht : Tendsto y (𝓝 0) (𝓝 (w196953.emb m x)) := by
    rw [← hy0]
    exact hy.continuousAt.tendsto
  refine ⟨g m x, hgd, fun s => w196953.w334975 m (y s), fun s => w196953.zeta m (y s), ?_, ?_, ?_, ?_, hnc, ?_, hH⟩
  · refine AnalyticAt.pi fun e => ?_
    have e1 : (fun s => w196953.w334975 m (y s) e) = fun s =>
        (w196953.w586492 m e : ℂ) + ((T m : ℝ) : ℂ) * (y s).1 (w196953.eg e) :=
      funext fun s => hF.w254282 m _ e
    rw [e1]
    exact analyticAt_const.add (analyticAt_const.mul (w520360 _ hy))
  · have e1 : (fun s => w196953.zeta m (y s)) = fun s => w065344 + w061356 (y s) :=
      funext fun s => hζ (y s)
    rw [e1]
    exact analyticAt_const.add (w862964 w061356 hy)
  · show w196953.zeta m (y 0) = x.1
    rw [hy0, hF.w782393 m x hx]
  · show w196953.w334975 m (y 0) = w519884 (g m x)
    rw [hy0, hF.w281465 m x hx]
  · filter_upwards [ht.eventually (w262127 _ hx'), w000881] with s h1 h2
    exact h1 h2.1 h2.2

section frame

variable {M : v827334} {T : ℕ → ℝ} {S : v623521 M.K 0} {g : w282877 M}
  {Λ : Submodule ℚ (Fin M.K → ℚ)} {Pm : M.ι → ℕ → MvPolynomial M.ι ℂ} {w196953 : v514832 M}

theorem w654384 {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] (hF : w766615 w196953 T S g Λ Pm)
    (m : ℕ) {u : W → X w196953.w417231 w196953.ℓ} {w : W} (hu : AnalyticAt ℂ u w) (e : M.ι) :
    AnalyticAt ℂ (fun s => w196953.w334975 m (u s) e) w := by
  have w221971 : (fun s => w196953.w334975 m (u s) e) =
      fun s => (w196953.w586492 m e : ℂ) + ((T m : ℝ) : ℂ) * (u s).1 (w196953.eg e) :=
    funext fun s => hF.w254282 m _ e
  rw [w221971]
  exact analyticAt_const.add (analyticAt_const.mul (w661762 _ hu))

theorem w169731 (hF : w766615 w196953 T S g Λ Pm) :
    ∀ᶠ m in w947202, ∀ x ∈ S m, ∀ y : ℂ → X w196953.w417231 w196953.ℓ, ContinuousAt y 0 → y 0 = w196953.emb m x →
      (∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, w196953.f i m (y s) = 0) ∧ w196953.h m (y s) = w196953.h m (w196953.emb m x) ∧
        w196953.w334975 m (y s) = w196953.w334975 m (w196953.emb m x) ∧ w196953.zeta m (y s) = w196953.zeta m (w196953.emb m x)) →
      ∀ᶠ s in 𝓝 (0 : ℂ), y s = w196953.emb m x := by
  filter_upwards [hF.w199536] with m hm
  intro x hx y hy hy0 w000881
  have hx' : w196953.emb m x ∈ w196953.w715144 S m := by
    unfold v514832.w715144
    exact Finset.mem_image_of_mem _ hx
  have ht : Tendsto y (𝓝 0) (𝓝 (w196953.emb m x)) := by
    rw [← hy0]
    exact hy.tendsto
  filter_upwards [ht.eventually (hm _ hx'), w000881] with s hs1 w344415
  exact hs1 w344415.1 w344415.2.1 w344415.2.2.1 w344415.2.2.2

theorem w198607 (hF : w766615 w196953 T S g Λ Pm) (m : ℕ) (x : X M.K 0) (hx : x ∈ S m) (k : ℕ)
    (w759249 : Fin k → M.ι) (hinj : Function.Injective w759249) (y : ℂ → X w196953.w417231 w196953.ℓ)
    (v : Fin k → ℂ)
    (w556797 : ∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, w196953.f i m (y s) = 0) ∧
      ∀ i, (y s).1 (w196953.eg (w759249 i)) = (w196953.emb m x).1 (w196953.eg (w759249 i)) + s * v i)
    (hLc : ∀ j, j ∉ Finset.univ.image w759249 → (Pm j m).vars ⊆ insert j (Finset.univ.image w759249) ∧
      MvPolynomial.eval (w519884 (g m x)) (w735241 j (Pm j m)) ≠ 0)
    (e : M.ι) : ∃ P : MvPolynomial (Fin 2) ℂ, P ≠ 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.eval ![s, w196953.w334975 m (y s) e] P = 0 := by
  classical
  set w847787 := Finset.univ.image w759249 with w632629
  set c := w196953.w334975 m (w196953.emb m x) with hc
  have hcx : c = w519884 (g m x) := by rw [hc, hF.w281465 m x hx]
  let β : M.ι → ℂ := fun e' =>
    if h : ∃ i, w759249 i = e' then ((T m : ℝ) : ℂ) * v h.choose else 0
  have hβ : ∀ i, β (w759249 i) = ((T m : ℝ) : ℂ) * v i := by
    intro i
    have h : ∃ i', w759249 i' = w759249 i := ⟨i, rfl⟩
    simp only [β, dif_pos h]
    rw [hinj h.choose_spec]
  have w513829 : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ e' ∈ w847787, w196953.w334975 m (y s) e' = c e' + β e' * s := by
    filter_upwards [w556797] with s hs
    intro e' w681963
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 w681963
    rw [hc, hF.w254282, hF.w254282, hs.2 i, hβ]
    ring
  by_cases he : e ∈ w847787
  · refine ⟨MvPolynomial.X 1 - MvPolynomial.C (c e) - MvPolynomial.C (β e) * MvPolynomial.X 0,
      ?_, ?_⟩
    · intro h0
      have h1 := congrArg (MvPolynomial.eval ![0, c e + 1]) h0
      simp at h1
    · filter_upwards [w513829] with s hs
      simp [hs e he]
  · obtain ⟨w211270, hlc⟩ := hLc e he
    let ψ : M.ι → MvPolynomial (Fin 2) ℂ := fun e' =>
      if e' = e then MvPolynomial.X 1 else MvPolynomial.C (c e') + MvPolynomial.C (β e') * MvPolynomial.X 0
    refine ⟨MvPolynomial.aeval ψ (Pm e m), ?_, ?_⟩
    · intro h0
      have h1 := congrArg (MvPolynomial.aeval (R := ℂ) ![(0 : Polynomial ℂ), Polynomial.X]) h0
      rw [w552381, map_zero] at h1
      have e2 : (fun e' => MvPolynomial.aeval ![(0 : Polynomial ℂ), Polynomial.X] (ψ e')) =
          fun e' => if e' = e then (Polynomial.X : Polynomial ℂ) else Polynomial.C (c e') := by
        funext e'
        by_cases h : e' = e
        · simp [ψ, h]
        · simp [ψ, h]
      rw [e2] at h1
      apply hlc
      rw [← hcx, ← w592557, h1, Polynomial.coeff_zero]
    · filter_upwards [w556797, w513829] with s hs hJs
      rw [w101353]
      obtain ⟨i0, w802658⟩ := hF.w674636 e
      rw [← hs.1 i0, w802658]
      apply w162548
      intro e' w681963
      rcases Finset.mem_insert.1 (w211270 w681963) with h | h
      · subst h
        simp [ψ]
      · by_cases h' : e' = e
        · subst h'
          simp [ψ]
        · simp only [ψ, if_neg h']
          rw [hJs e' h]
          simp [mul_comm]

theorem w643036 (hF : w766615 w196953 T S g Λ Pm) (m : ℕ) (x : X M.K 0) (hx : x ∈ S m) (k : ℕ)
    (w759249 : Fin k → M.ι) (hinj : Function.Injective w759249) (Θ : (Fin k → ℂ) → X w196953.w417231 w196953.ℓ)
    (hΘ : AnalyticAt ℂ Θ 0) (w423507 : Θ 0 = w196953.emb m x)
    (w310102 : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), (∀ i, w196953.f i m (Θ v) = 0) ∧
      w196953.h m (Θ v) = w196953.h m (w196953.emb m x) ∧
      ∀ i, (Θ v).1 (w196953.eg (w759249 i)) = (w196953.emb m x).1 (w196953.eg (w759249 i)) + v i)
    (hLc : ∀ j, j ∉ Finset.univ.image w759249 → (Pm j m).vars ⊆ insert j (Finset.univ.image w759249) ∧
      MvPolynomial.eval (w519884 (g m x)) (w735241 j (Pm j m)) ≠ 0)
    (w315257 : ∃ (w065344 : Fin M.K → ℂ) (w061356 : X w196953.w417231 w196953.ℓ →ₗ[ℂ] (Fin M.K → ℂ)),
      ∀ x, w196953.zeta m x = w065344 + w061356 x)
    (w378442 : ∀ y : ℂ → X w196953.w417231 w196953.ℓ, AnalyticAt ℂ y 0 → y 0 = w196953.emb m x →
      (∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, w196953.f i m (y s) = 0) ∧ w196953.h m (y s) = w196953.h m (w196953.emb m x)) →
      ¬ (∀ᶠ s in 𝓝 (0 : ℂ), w196953.zeta m (y s) = x.1) →
      (∀ e e' : M.ι, ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ),
        MvPolynomial.eval ![w196953.w334975 m (y s) e, w196953.w334975 m (y s) e'] H = 0) →
      w426494 M m x.1)
    (hnA : ¬ w426494 M m x.1) :
    ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), w196953.zeta m (Θ v) = x.1 := by
  obtain ⟨w065344, w061356, hζ⟩ := w315257
  by_contra hnc
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hΘ.eventually_analyticAt.and w310102)
  have hex : ∃ v ∈ Metric.ball (0 : Fin k → ℂ) (ε / 2), w196953.zeta m (Θ v) ≠ x.1 := by
    by_contra h
    push Not at h
    exact hnc (Metric.eventually_nhds_iff_ball.2 ⟨ε / 2, by linarith, h⟩)
  obtain ⟨v, w573381, w525928⟩ := hex
  let y : ℂ → X w196953.w417231 w196953.ℓ := fun s => Θ (s • v)
  have hmem : ∀ s ∈ Metric.ball (0 : ℂ) 2, s • v ∈ Metric.ball (0 : Fin k → ℂ) ε := by
    intro s hs
    rw [Metric.mem_ball, dist_zero_right] at hs w573381 ⊢
    rw [norm_smul]
    nlinarith [norm_nonneg s, norm_nonneg v]
  have hyA : ∀ s ∈ Metric.ball (0 : ℂ) 2, AnalyticAt ℂ y s := fun s hs =>
    AnalyticAt.comp (g := Θ) (f := fun s : ℂ => s • v) (hball _ (hmem s hs)).1
      (analyticAt_id.smul analyticAt_const)
  have hy0 : y 0 = w196953.emb m x := by simp [y, w423507]
  have w745081 : Tendsto (fun s : ℂ => s • v) (𝓝 0) (𝓝 0) := by
    have hc : Continuous fun s : ℂ => s • v := continuous_id.smul continuous_const
    simpa only [zero_smul] using hc.tendsto 0
  have w556797 := w745081.eventually w310102
  have w360128 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 2 := Metric.mem_ball_self (by norm_num)
  apply hnA
  refine w378442 y (hyA 0 w360128) hy0 (w556797.mono fun s hs => ⟨hs.1, hs.2.1⟩) ?_ ?_
  · intro w100591
    have w338755 : AnalyticOnNhd ℂ (fun s => w196953.zeta m (y s)) (Metric.ball 0 2) := by
      intro s hs
      have e : (fun s => w196953.zeta m (y s)) = fun s => w065344 + w061356 (y s) := funext fun s => hζ _
      rw [e]
      exact analyticAt_const.add (w139738 w061356 (hyA s hs))
    have w214820 := w338755.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball (0 : ℂ) 2).isPreconnected w360128 w100591
    have h1 : (1 : ℂ) ∈ Metric.ball (0 : ℂ) 2 := by
      rw [Metric.mem_ball, dist_zero_right, norm_one]
      norm_num
    apply w525928
    have := w214820 h1
    simpa [y] using this
  · intro e e'
    have w835028 : ∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, w196953.f i m (y s) = 0) ∧
        ∀ i, (y s).1 (w196953.eg (w759249 i)) = (w196953.emb m x).1 (w196953.eg (w759249 i)) + s * v i := by
      filter_upwards [w556797] with s hs
      refine ⟨hs.1, fun i => ?_⟩
      have := hs.2.2 i
      simpa [y] using this
    obtain ⟨P, hP, hPe⟩ := w198607 hF m x hx k w759249 hinj y v w835028 hLc e
    obtain ⟨Q, hQ, hQe⟩ := w198607 hF m x hx k w759249 hinj y v w835028 hLc e'
    exact w184629 (w654384 hF m (hyA 0 w360128) e) (w654384 hF m (hyA 0 w360128) e') hP hQ hPe hQe

theorem w659248 (hM : w377371 M) (hF : w766615 w196953 T S g Λ Pm) (m : ℕ) (x : X M.K 0) (hx : x ∈ S m)
    (k : ℕ) (w759249 : Fin k → M.ι) (hinj : Function.Injective w759249) (hTm : T m ≠ 0)
    (Θ : (Fin k → ℂ) → X w196953.w417231 w196953.ℓ) (hΘ : AnalyticAt ℂ Θ 0) (w423507 : Θ 0 = w196953.emb m x)
    (w310102 : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), (∀ i, w196953.f i m (Θ v) = 0) ∧
      w196953.h m (Θ v) = w196953.h m (w196953.emb m x) ∧
      ∀ i, (Θ v).1 (w196953.eg (w759249 i)) = (w196953.emb m x).1 (w196953.eg (w759249 i)) + v i)
    (w100591 : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), w196953.zeta m (Θ v) = x.1)
    (w262127 : ∀ᶠ x'' in 𝓝 (w196953.emb m x), (∀ i, w196953.f i m x'' = 0) →
      w196953.h m x'' = w196953.h m (w196953.emb m x) → M.w287700 m (w196953.w334975 m x'') (w196953.zeta m x'')) :
    (w085148 (fun v => w196953.w334975 m (Θ v)) 0).IsPrime ∧
    (∀ e, Pm e m ∈ w085148 (fun v => w196953.w334975 m (Θ v)) 0) ∧
    (∀ F : MvPolynomial M.ι ℂ, F.vars ⊆ Finset.univ.image w759249 →
      F ∈ w085148 (fun v => w196953.w334975 m (Θ v)) 0 → F = 0) ∧
    (∀ l, M.R l m x.1 ∈ w085148 (fun v => w196953.w334975 m (Θ v)) 0) ∧
    (∀ F ∈ w085148 (fun v => w196953.w334975 m (Θ v)) 0,
      MvPolynomial.eval (w519884 (g m x)) F = 0) := by
  refine ⟨w521381 fun e => w654384 hF m hΘ e, ?_, ?_, ?_, ?_⟩
  · intro e
    obtain ⟨i0, w802658⟩ := hF.w674636 e
    rw [w406797]
    filter_upwards [w310102] with v w573381
    show MvPolynomial.eval (w196953.w334975 m (Θ v)) (Pm e m) = 0
    rw [← w802658]
    exact w573381.1 i0
  · intro F w599514 w115941
    refine w891224 hTm hinj (fun e => (w196953.w586492 m e : ℂ)) (fun e => (w196953.emb m x).1 (w196953.eg e))
      ?_ w599514 w115941
    filter_upwards [w310102] with v w573381
    intro i
    show w196953.w334975 m (Θ v) (w759249 i) = (w196953.w586492 m (w759249 i) : ℂ) +
      ((T m : ℝ) : ℂ) * ((w196953.emb m x).1 (w196953.eg (w759249 i)) + v i)
    rw [hF.w254282, w573381.2.2 i]
  · intro l
    rw [w406797]
    have ht : Tendsto Θ (𝓝 0) (𝓝 (w196953.emb m x)) := by
      rw [← w423507]
      exact hΘ.continuousAt.tendsto
    filter_upwards [w310102, w100591, ht.eventually w262127] with v w573381 hz hA
    have hR := hM.w779143 m _ _ (hA w573381.1 w573381.2.1) l
    rw [hz] at hR
    exact hR
  · intro F w115941
    have h0 : MvPolynomial.eval (w196953.w334975 m (Θ 0)) F = 0 := (w406797.1 w115941).self_of_nhds
    rw [w423507, hF.w281465 m x hx] at h0
    exact h0

end frame

theorem w265102 : w907947 := by
  intro w394784 M T S g Λ Pm w196953 k w759249 hT w829054 hF hLc S' hS' w886819 w169809
  set w847787 := Finset.univ.image w759249 with w632629
  have w126169 : ∀ᶠ m in w947202, ∀ j : M.ι, j ∉ w847787 → ((Pm j m).vars ⊆ insert j w847787 ∧
      ∀ x ∈ S m, MvPolynomial.eval (w519884 (g m x)) (w735241 j (Pm j m)) ≠ 0) := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases hj : j ∈ w847787
    · exact Filter.Eventually.of_forall fun _ h => absurd hj h
    · exact (hLc j hj).mono fun m hm _ => hm
  obtain ⟨η, -, hcard⟩ := w886819
  obtain ⟨m, h1, h2, h3, h4, h5, w911673⟩ := ((w394784 M T S g Λ Pm w196953 hF).and (w829054.and (w126169.and
    (w169809.and (hcard.and (w169731 hF)))))).exists
  have hpos : 0 < ((S' m).card : ℝ) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith [hT.2 m]) η) h5
  obtain ⟨x', hx'⟩ := Finset.card_pos.1 (by exact_mod_cast hpos)
  have w422418 := hS' m hx'
  unfold v514832.w715144 at w422418
  obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 w422418
  obtain ⟨y, hyA, hy0, w590547, w556797⟩ := h4 x' hx'
  subst hxe
  have hyc : ContinuousAt y 0 := hyA.continuousAt
  set c := w196953.w334975 m (w196953.emb m x) with hc
  have hcx : c = w519884 (g m x) := by rw [hc, hF.w281465 m x hx]
  have w191502 : ∀ᶠ u in 𝓝 (0 : ℂ), ∀ e ∈ w847787, w196953.w334975 m (y u) e = c e := by
    filter_upwards [w556797] with u hu
    intro e he
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he
    rw [hc, hF.w254282, hF.w254282]
    have := congrFun hu.2.2 i
    simp only [Function.comp] at this
    rw [this]
  have w023342 : ∀ e : M.ι, ∀ᶠ u in 𝓝 (0 : ℂ), w196953.w334975 m (y u) e = c e := by
    intro e
    by_cases he : e ∈ w847787
    · exact w191502.mono fun u hu => hu e he
    · obtain ⟨w211270, hlc⟩ := h3 e he
      have w269405 := hlc x hx
      set Q : Polynomial ℂ := MvPolynomial.aeval (fun e' => if e' = e then (Polynomial.X : Polynomial ℂ)
        else Polynomial.C (c e')) (Pm e m) with w880091
      have hQ : Q ≠ 0 := by
        intro h0
        apply w269405
        rw [← hcx, ← w592557, ← w880091, h0, Polynomial.coeff_zero]
      have hφc : ContinuousAt (fun u => w196953.w334975 m (y u) e) 0 := by
        have : (fun u => w196953.w334975 m (y u) e) =
            fun u => (w196953.w586492 m e : ℂ) + ((T m : ℝ) : ℂ) * (y u).1 (w196953.eg e) :=
          funext fun u => hF.w254282 m _ e
        rw [this]
        exact continuousAt_const.add (continuousAt_const.mul
          ((continuous_apply _).continuousAt.comp (continuous_fst.continuousAt.comp hyc)))
      have w432456 : ∀ᶠ u in 𝓝 (0 : ℂ), w196953.w334975 m (y u) e ∈ {a : ℂ | Q.IsRoot a} := by
        filter_upwards [w556797, w191502] with u hu w513829
        obtain ⟨i0, w802658⟩ := hF.w674636 e
        have h0 : MvPolynomial.eval (w196953.w334975 m (y u)) (Pm e m) = 0 := by
          rw [← w802658]
          exact hu.1 i0
        show Polynomial.eval _ Q = 0
        rw [← Polynomial.coe_aeval_eq_eval, w880091, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
        rw [← h0, ← MvPolynomial.coe_aeval_eq_eval]
        apply w162548
        intro i hi
        rcases Finset.mem_insert.1 (w211270 hi) with h | h
        · subst h
          simp
        · by_cases w278394 : i = e
          · subst w278394
            simp
          · simp only [if_neg w278394, Polynomial.coe_aeval_eq_eval, Polynomial.eval_C]
            exact (w513829 i h).symm
      have := w579394 hφc (Polynomial.finite_setOfPred_isRoot hQ) w432456
      refine this.mono fun u hu => ?_
      rw [hu, hy0]
  have w783857 : ∀ᶠ u in 𝓝 (0 : ℂ), w196953.w334975 m (y u) = w196953.w334975 m (w196953.emb m x) := by
    filter_upwards [Filter.eventually_all.2 w023342] with u hu
    funext e
    exact hu e
  apply (h2 x hx).2
  refine h1 x hx (h2 x hx).1 y hyA hy0 ?_ ?_ ?_
  · exact w556797.mono fun u hu => ⟨hu.1, hu.2.1⟩
  · intro hz
    have w315725 := w911673 x hx y hyc hy0 ((w556797.and (w783857.and hz)).mono fun u hu =>
      ⟨hu.1.1, hu.1.2.1, hu.2.1, by rw [hu.2.2, hF.w782393 m x hx]⟩)
    apply w590547
    rw [Filter.EventuallyEq.deriv_eq (f := fun _ => w196953.emb m x) w315725]
    exact deriv_const _ _
  · intro e e'
    refine ⟨MvPolynomial.X 0 - MvPolynomial.C (c e), ?_, w783857.mono fun u hu => by simp [hu, hc]⟩
    intro h0
    have h1 := congrArg (MvPolynomial.eval (fun _ => c e + 1)) h0
    simp at h1

theorem w455643 : w215857 := by
  intro w742729 M T S g k w847787 hT w829054 w886819 w403735 hcard
  classical
  obtain ⟨δ, hδ, hrel⟩ := w403735
  let w211949 : M.ι → ℕ → MvPolynomial M.ι ℂ → Prop := fun j m G =>
    G ≠ 0 ∧ G.vars ⊆ insert j w847787 ∧ G.totalDegree ≤ δ ∧
      ∀ x ∈ S m, MvPolynomial.eval (w519884 (g m x)) G = 0
  let w141995 : M.ι → ℕ → MvPolynomial M.ι ℂ := fun j m =>
    if h : j ∉ w847787 ∧ ∃ G, w211949 j m G then h.2.choose else 0
  have w723505 : ∀ j, j ∉ w847787 → ∀ᶠ m in w947202, w211949 j m (w141995 j m) := by
    intro j hj
    have w513829 : w933225 δ S g (insert j w847787) := hrel _ (by rw [Finset.card_insert_of_notMem hj, hcard])
    refine w513829.mono fun m hm => ?_
    have hh : j ∉ w847787 ∧ ∃ G, w211949 j m G := ⟨hj, hm⟩
    simp only [w141995, dif_pos hh]
    exact hh.2.choose_spec
  have w795580 : ∀ e m, (w141995 e m).totalDegree ≤ δ := by
    intro e m
    by_cases hh : e ∉ w847787 ∧ ∃ G, w211949 e m G
    · simp only [w141995, dif_pos hh]
      exact hh.2.choose_spec.2.2.1
    · simp only [w141995, dif_neg hh, MvPolynomial.totalDegree_zero]
      exact Nat.zero_le _
  let F : Option M.ι → w211555 (X M.K 0) := fun o m =>
    match o with
    | none => (S m).filter fun x => ∀ j, j ∉ w847787 →
        MvPolynomial.eval (w519884 (g m x)) (w735241 j (w141995 j m)) ≠ 0
    | some j => (S m).filter fun x => j ∉ w847787 ∧
        MvPolynomial.eval (w519884 (g m x)) (w735241 j (w141995 j m)) = 0
  have hcov : ∀ᶠ m in w947202, ∀ x ∈ S m, ∃ o, x ∈ F o m := by
    refine Filter.Eventually.of_forall fun m x hx => ?_
    by_cases h : ∀ j, j ∉ w847787 → MvPolynomial.eval (w519884 (g m x)) (w735241 j (w141995 j m)) ≠ 0
    · exact ⟨none, Finset.mem_filter.2 ⟨hx, h⟩⟩
    · push Not at h
      obtain ⟨j, hj, h0⟩ := h
      exact ⟨some j, Finset.mem_filter.2 ⟨hx, hj, h0⟩⟩
  obtain ⟨o, S', hsub, w456627, hF⟩ := w742729 (X M.K 0) T hT.1 S (Option M.ι) F w886819 hcov
  refine ⟨S', hsub, w456627, ?_⟩
  cases o with
  | none =>
    right
    refine ⟨w141995, δ, hδ, w795580, ?_, ?_⟩
    · intro e
      by_cases he : e ∈ w847787
      · refine Filter.Eventually.of_forall fun m x _ => ?_
        have hh : ¬ (e ∉ w847787 ∧ ∃ G, w211949 e m G) := fun h => h.1 he
        simp only [w141995, dif_neg hh, map_zero]
      · exact (w723505 e he).mono fun m hm x hx => hm.2.2.2 x (hsub m hx)
    · intro j hj
      refine (w723505 j hj).mono fun m hm => ⟨hm.2.1, fun x hx => ?_⟩
      exact (Finset.mem_filter.1 (hF m hx)).2 j hj
  | some j =>
    left
    by_cases hj : j ∈ w847787
    · exfalso
      have w488389 : S' = fun _ => (∅ : Finset (X M.K 0)) := by
        funext m
        refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
        exact (Finset.mem_filter.1 (hF m hx)).2.1 hj
      rw [w488389] at w456627
      exact w276671 T hT.1 w456627
    · refine ⟨δ, (w723505 j hj).mono fun m hm => ?_⟩
      refine ⟨w735241 j (w141995 j m), w558862 j hm.1, ?_, (w874593 j _).trans hm.2.2.1,
        fun x hx => (Finset.mem_filter.1 (hF m hx)).2.2⟩
      intro i hi
      have hi' := w083919 j _ hi
      rw [Finset.mem_erase] at hi'
      rcases Finset.mem_insert.1 (hm.2.1 hi'.2) with h | h
      · exact absurd h hi'.1
      · exact h

theorem w542957 : w127170 := by
  intro hC w394784 w742729 M T S g Λ Pm w196953 k w759249 δ hM hk hinj hT w829054 hF hLc hδ w795580 S' hS' w886819 w169809
  classical
  set w847787 := Finset.univ.image w759249 with w632629
  have w126169 : ∀ᶠ m in w947202, ∀ j : M.ι, j ∉ w847787 → ((Pm j m).vars ⊆ insert j w847787 ∧
      ∀ x ∈ S m, MvPolynomial.eval (w519884 (g m x)) (w735241 j (Pm j m)) ≠ 0) := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases hj : j ∈ w847787
    · exact Filter.Eventually.of_forall fun _ h => absurd hj h
    · exact (hLc j hj).mono fun m hm _ => hm
  obtain ⟨C0, hz⟩ := hF.w232487
  have hz' : ∀ᶠ m in w947202, ∃ (w065344 : Fin M.K → ℂ) (w061356 : X w196953.w417231 w196953.ℓ →ₗ[ℂ] (Fin M.K → ℂ)),
      ∀ x, w196953.zeta m x = w065344 + w061356 x :=
    hz.mono fun m hm => by
      obtain ⟨w065344, w061356, h1, -⟩ := hm
      exact ⟨w065344, w061356, h1⟩
  let w166801 : ℕ → X w196953.w417231 w196953.ℓ → (Fin k → ℂ) → X w196953.w417231 w196953.ℓ := fun m x' =>
    if h : w211692.GL.w713806 w196953.f w196953.h (w196953.eg ∘ w759249) m x' then h.choose else fun _ => x'
  let pc : ℕ → X w196953.w417231 w196953.ℓ → Ideal (MvPolynomial M.ι ℂ) := fun m x' =>
    w085148 (fun v => w196953.w334975 m (w166801 m x' v)) 0
  have w253490 : w538744 (w196953.pull S S') S := fun m x hx => (Finset.mem_filter.1 hx).1
  have w167635 : ∀ᶠ m in w947202, ∀ x ∈ w196953.pull S S' m,
      (pc m (w196953.emb m x)).IsPrime ∧ (∀ e, Pm e m ∈ pc m (w196953.emb m x)) ∧
      (∀ F : MvPolynomial M.ι ℂ, F.vars ⊆ w847787 → F ∈ pc m (w196953.emb m x) → F = 0) ∧
      (∀ l, M.R l m x.1 ∈ pc m (w196953.emb m x)) ∧
      (∀ F ∈ pc m (w196953.emb m x), MvPolynomial.eval (w519884 (g m x)) F = 0) := by
    filter_upwards [w394784 M T S g Λ Pm w196953 hF, w829054, w126169, w169809, hF.encode, hz'] with m h1 h2 h3 h4 h5 w911673
    intro x hx
    obtain ⟨hxS, w051468⟩ := Finset.mem_filter.1 hx
    have w565682 : w211692.GL.w713806 w196953.f w196953.h (w196953.eg ∘ w759249) m (w196953.emb m x) := h4 _ w051468
    have hΘ : w166801 m (w196953.emb m x) = w565682.choose := by simp only [w166801, dif_pos w565682]
    have hs := w565682.choose_spec
    rw [← hΘ] at hs
    obtain ⟨hA, w671926, w445462⟩ := hs
    have w328469 : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), (∀ i, w196953.f i m (w166801 m (w196953.emb m x) v) = 0) ∧
        w196953.h m (w166801 m (w196953.emb m x) v) = w196953.h m (w196953.emb m x) ∧
        ∀ i, (w166801 m (w196953.emb m x) v).1 (w196953.eg (w759249 i)) = (w196953.emb m x).1 (w196953.eg (w759249 i)) + v i :=
      w445462.mono fun v w573381 => ⟨w573381.1, w573381.2.1, fun i => by
        have := congrFun w573381.2.2 i
        simpa using this⟩
    have w751942 : ∀ j, j ∉ w847787 → (Pm j m).vars ⊆ insert j w847787 ∧
        MvPolynomial.eval (w519884 (g m x)) (w735241 j (Pm j m)) ≠ 0 :=
      fun j hj => ⟨(h3 j hj).1, (h3 j hj).2 x hxS⟩
    have w100591 := w643036 hF m x hxS k w759249 hinj (w166801 m (w196953.emb m x)) hA w671926 w328469 w751942 w911673
      (h1 x hxS (h2 x hxS).1) (h2 x hxS).2
    have hx' : w196953.emb m x ∈ w196953.w715144 S m := Finset.mem_image_of_mem _ hxS
    have hTm : T m ≠ 0 := (by linarith [hT.2 m] : (0 : ℝ) < T m).ne'
    exact w659248 hM hF m x hxS k w759249 hinj hTm (w166801 m (w196953.emb m x)) hA w671926 w328469 w100591
      (h5 _ hx')
  have hne' : ∀ᶠ m in w947202, (S' m).Nonempty := by
    obtain ⟨η, -, hc⟩ := w886819
    filter_upwards [hc] with m hm
    have hpos : 0 < ((S' m).card : ℝ) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith [hT.2 m]) η) hm
    exact Finset.card_pos.1 (by exact_mod_cast hpos)
  let Ps : ℕ → Finset (Ideal (MvPolynomial M.ι ℂ)) := fun m =>
    (w196953.pull S S' m).image fun x => pc m (w196953.emb m x)
  have hcard : ∀ᶠ m in w947202, (Ps m).card ≤ δ ^ (Fintype.card M.ι) := by
    filter_upwards [w167635, w126169, hne'] with m hm hlc hnm
    obtain ⟨x', hx'⟩ := hnm
    have w422418 := hS' m hx'
    unfold v514832.w715144 at w422418
    obtain ⟨x0, w275869, -⟩ := Finset.mem_image.1 w422418
    refine w784677 hC w847787 δ hδ (fun j => Pm j m) ?_ (Ps m) ?_
    · intro j hj
      refine ⟨?_, (hlc j hj).1, w795580 j m⟩
      intro h0
      have w918091 : Pm j m = 0 := h0
      apply (hlc j hj).2 x0 w275869
      rw [w918091]
      simp [w735241]
    · intro P hP
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hP
      obtain ⟨hp1, hp2, hp3, -, -⟩ := hm x hx
      exact ⟨hp1, fun j _ => hp2 j, fun F w599514 w115941 => hp3 F w599514 w115941⟩
  set K := δ ^ (Fintype.card M.ι) with hK
  let col : ℕ → X M.K 0 → ℕ := fun m x => min ((Ps m).toList.idxOf (pc m (w196953.emb m x))) K
  let w609625 : Fin (K + 1) → w211555 (X M.K 0) := fun i m =>
    (w196953.pull S S' m).filter fun x => col m x = i.val
  have hcov : ∀ᶠ m in w947202, ∀ x ∈ w196953.pull S S' m, ∃ i, x ∈ w609625 i m :=
    Filter.Eventually.of_forall fun m x hx =>
      ⟨⟨col m x, Nat.lt_succ_of_le (min_le_right _ _)⟩, Finset.mem_filter.2 ⟨hx, rfl⟩⟩
  have w134107 : w524132 T (w196953.pull S S') := by
    obtain ⟨η, hη, hc⟩ := w886819
    refine ⟨η, hη, hc.mono fun m hm => le_trans hm ?_⟩
    have hsub : S' m ⊆ (w196953.pull S S' m).image (w196953.emb m) := by
      intro x' hx'
      have w422418 := hS' m hx'
      unfold v514832.w715144 at w422418
      obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.1 w422418
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hxS, hx'⟩)
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
  obtain ⟨i, S'', hsub, w613773, hFi⟩ :=
    w742729 (X M.K 0) T hT.1 (w196953.pull S S') (Fin (K + 1)) w609625 w134107 hcov
  have w188836 : ∀ᶠ m in w947202, (S'' m).Nonempty := by
    obtain ⟨η, -, hc⟩ := w613773
    filter_upwards [hc] with m hm
    have hpos : 0 < ((S'' m).card : ℝ) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith [hT.2 m]) η) hm
    exact Finset.card_pos.1 (by exact_mod_cast hpos)
  let p0 : ℕ → X M.K 0 := fun m => if h : (S'' m).Nonempty then h.choose else 0
  refine ⟨S'', fun m _ => g m (p0 m), hsub, w613773, ?_, ?_⟩
  · filter_upwards [w167635, w829054, hcard, w188836] with m hm hR hc hn
    intro x hx
    have hp0 : p0 m ∈ S'' m := by
      simp only [p0, dif_pos hn]
      exact hn.choose_spec
    have hxP := hsub m hx
    have w309611 := hsub m hp0
    have hxS := w253490 m hxP
    have w199828 := w253490 m w309611
    have w978027 : pc m (w196953.emb m x) ∈ (Ps m).toList :=
      Finset.mem_toList.2 (Finset.mem_image_of_mem _ hxP)
    have hm0 : pc m (w196953.emb m (p0 m)) ∈ (Ps m).toList :=
      Finset.mem_toList.2 (Finset.mem_image_of_mem _ w309611)
    have hlt : ∀ P ∈ (Ps m).toList, (Ps m).toList.idxOf P ≤ K := fun P hP =>
      (List.idxOf_lt_length_of_mem hP).le.trans (by rw [Finset.length_toList]; exact hc)
    have c1 := (Finset.mem_filter.1 (hFi m hx)).2
    have c2 := (Finset.mem_filter.1 (hFi m hp0)).2
    simp only [col, min_eq_left (hlt _ w978027), min_eq_left (hlt _ hm0)] at c1 c2
    have w789555 : pc m (w196953.emb m x) = pc m (w196953.emb m (p0 m)) :=
      (List.idxOf_inj w978027).1 (c1.trans c2.symm)
    obtain ⟨w347513, -⟩ := hR _ w199828
    obtain ⟨w870417, w845439⟩ := hR x hxS
    refine ⟨?_, w845439⟩
    refine hM.swap m (g m x) (g m (p0 m)) x.1 (p0 m).1 w870417 w347513 fun l => ?_
    have hmem := (hm x hxP).2.2.2.1 l
    rw [w789555] at hmem
    exact (hm _ w309611).2.2.2.2 _ hmem
  · filter_upwards [w188836] with m hn
    exact ⟨g m (p0 m), fun x _ => rfl⟩

theorem w642921 {M : v827334} {T : ℕ → ℝ} {S : v623521 M.K 0} {g : w282877 M}
    {Λ : Submodule ℚ (Fin M.K → ℚ)} {Pm : M.ι → ℕ → MvPolynomial M.ι ℂ} {w196953 : v514832 M}
    (hT : w211692.GL.w355979 T) (hF : w766615 w196953 T S g Λ Pm) (S' : v623521 w196953.w417231 w196953.ℓ)
    (w005232 : ∀ C : ℝ, ∀ᶠ m in w947202, ∃ t0 : Fin w196953.w417231 → ℂ, ∀ x ∈ S' m, ‖x.1 - t0‖ ≤ T m ^ (-C)) :
    w484076 (w196953.pull S S') g := by
  filter_upwards [w005232 2, hT.1.eventually_ge_atTop 3] with m hm h3
  obtain ⟨t0, w846707⟩ := hm
  have w337249 : 0 < T m := by linarith
  have key : ∀ x ∈ w196953.pull S S' m, ∀ x' ∈ w196953.pull S S' m, g m x = g m x' := by
    intro x hx x' hx'
    obtain ⟨h1, h2⟩ := w661484.mp hx
    obtain ⟨w860464, h2'⟩ := w661484.mp hx'
    funext e
    have e1 := w622255 hF h1 e
    have e2 := w622255 hF w860464 e
    have w747348 := (norm_le_pi_norm _ (w196953.eg e)).trans (w846707 _ h2)
    have w583709 := (norm_le_pi_norm _ (w196953.eg e)).trans (w846707 _ h2')
    have w694113 : (((g m x e - g m x' e : ℤ)) : ℂ) = ((T m : ℝ) : ℂ) *
        (((w196953.emb m x).1 - t0) (w196953.eg e) - ((w196953.emb m x').1 - t0) (w196953.eg e)) := by
      simp only [w519884] at e1 e2
      simp only [Pi.sub_apply]
      push_cast
      linear_combination e1 - e2
    have w033666 : T m ^ (-(2 : ℝ)) = (T m * T m)⁻¹ := by
      rw [Real.rpow_neg w337249.le, Real.rpow_two, sq]
    have w462446 : ‖(((g m x e - g m x' e : ℤ)) : ℂ)‖ < 1 := by
      rw [w694113, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos w337249]
      have := (norm_sub_le _ _).trans (add_le_add w747348 w583709)
      rw [w033666] at this
      calc T m * _ ≤ T m * ((T m * T m)⁻¹ + (T m * T m)⁻¹) := mul_le_mul_of_nonneg_left this w337249.le
        _ = 2 / T m := by field_simp; ring
        _ < 1 := by rw [div_lt_one w337249]; linarith
    rw [Complex.norm_intCast] at w462446
    have w810668 : |g m x e - g m x' e| < 1 := by exact_mod_cast w462446
    have := Int.abs_lt_one_iff.mp w810668
    omega
  by_cases hn : (w196953.pull S S' m).Nonempty
  · obtain ⟨x0, hx0⟩ := hn
    exact ⟨g m x0, fun x hx => key x hx x0 hx0⟩
  · exact ⟨0, fun x hx => absurd ⟨x, hx⟩ hn⟩

def w942774 (M : v827334) (T : ℕ → ℝ) : Prop :=
  ∀ (S : v623521 M.K 0) (g : w282877 M), w167928 M S g → w524132 T S → w484076 S g → False

theorem v388482 (M : v827334) (T : ℕ → ℝ) (hM : w377371 M) (fr : w662694 M T) (kill : w942774 M T)
    (S : v623521 M.K 0) (g : w282877 M) (w847787 : Finset M.ι) (hT : w211692.GL.w355979 T) (hR : w167928 M S g)
    (hB : w524132 T S) (hK : w956560 S g w847787.card) :
    ∃ S' : v623521 M.K 0, w538744 S' S ∧ w524132 T S' ∧ w523437 S' g w847787 := by
  classical
  have pf := w211692.F.w921727.w207411
  obtain ⟨S1, hs1, hB1, hc1⟩ := w455643 pf M T S g w847787.card w847787 hT hR hB hK rfl
  have hR1 : w167928 M S1 g := w758804 hR hs1
  rcases hc1 with hrel | ⟨Pm, δ, hδ, w795580, w307406, hlc⟩
  · exact ⟨S1, hs1, hB1, hrel⟩
  obtain ⟨w005260, w122819, w503436, w627551⟩ := w211692.GL.w875832.w779200 M.K T S1 hB1
  have w840424 : w167928 M w005260 g := w758804 hR1 w122819
  obtain ⟨w736679, w196953, w940935, w515378, hF⟩ := fr w005260 g hT w840424 w503436 w627551 Pm δ w795580
    (fun e => w758804 (w307406 e) w122819)
  have w540849 : w167928 M w736679 g := w758804 w840424 w940935
  have w994249 : w538744 w736679 S1 := w397668 w940935 w122819
  have w815049 : w538744 w736679 S := w397668 w994249 hs1
  let w759249 : Fin w847787.card → M.ι := fun i => ((w847787.equivFin.symm i : w847787) : M.ι)
  have hJi : Function.Injective w759249 := Subtype.val_injective.comp w847787.equivFin.symm.injective
  have w583350 : Finset.univ.image w759249 = w847787 := by
    ext e
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact (w847787.equivFin.symm i).2
    · intro he
      exact ⟨w847787.equivFin ⟨e, he⟩, by simp [w759249]⟩
  have w986086 : w448496 w736679 g Pm (Finset.univ.image w759249) := by
    rw [w583350]
    exact w230613 hlc w994249
  obtain ⟨w434634, hInt, w275348⟩ := w185772 M T w736679 g (w211692.GL.Loc T w005260) Pm w196953 hT hF
  obtain ⟨S', hs', hB', hex⟩ := w211692.v527048.w526903 w196953.w417231 w196953.ℓ w196953.w173738 w196953.w342662 w847787.card T hT.1
    (w196953.w715144 w736679) (w434634 w515378)
    hF.base w196953.f hF.w261823 hF.w206765 w196953.h hF.w834649 (w196953.eg ∘ w759249) (hF.w298176.comp hJi)
    (hInt w847787.card w759249)
  obtain ⟨hps, w386718⟩ := w275348 S' hs' hB'
  have hpS : w538744 (w196953.pull w736679 S') S := w397668 hps w815049
  rcases hex with hw | ⟨w578897, hrel⟩ | ⟨-, -, w005232⟩ | h4 | ⟨w578897, h5⟩
  · obtain ⟨v, w865778, w573381⟩ := w954991 M T w736679 g (w211692.GL.Loc T w005260) Pm w196953 hT hF S' hs' hw
    rw [w627551 _ (w397668 hps w940935) w386718] at w573381
    exact (w865778 w573381).elim
  · refine ⟨w196953.pull w736679 S', hpS, w386718, ?_⟩
    have h2 := w080237 M T w736679 g (w211692.GL.Loc T w005260) Pm w196953 hT hF w847787.card w759249 hJi S' hs' hrel
    rwa [w583350] at h2
  · exact (kill _ g (w758804 hR hpS) w386718 (w642921 hT hF S' w005232)).elim
  · exact (w265102 w245799 M T w736679 g (w211692.GL.Loc T w005260) Pm w196953 w847787.card w759249 hT w540849 hF w986086 S' hs'
      hB' h4).elim
  · obtain ⟨S'', g', -, w975661, hR'', hC''⟩ := w542957 w211692.B.v232118.w419360 w245799 pf M T w736679
      g (w211692.GL.Loc T w005260) Pm w196953 w847787.card w759249 δ hM w578897 hJi hT w540849 hF w986086 hδ w795580 S' hs' hB' h5
    exact (kill S'' g' hR'' w975661 hC'').elim

theorem v467982 (M : v827334) (T : ℕ → ℝ) (hM : w377371 M) (fr : w662694 M T) (kill : w942774 M T)
    (S : v623521 M.K 0) (g : w282877 M) (hT : w211692.GL.w355979 T) (hR : w167928 M S g) (hB : w524132 T S) : False := by
  classical
  have key : ∀ (k : ℕ) (S : v623521 M.K 0), w167928 M S g → w524132 T S → w956560 S g k → False := by
    intro k
    induction k with
    | zero =>
      intro S hR hB hK
      obtain ⟨S', -, hB', h⟩ := v388482 M T hM fr kill S g ∅ hT hR hB hK
      exact w900230 hT hB' h
    | succ k ih =>
      intro S hR hB hK
      have step : ∀ 𝒥 : Finset (Finset M.ι), (∀ J ∈ 𝒥, J.card = k + 1) →
          ∃ (S' : v623521 M.K 0) (δ : ℕ), w538744 S' S ∧ w524132 T S' ∧ 1 ≤ δ ∧
            ∀ J ∈ 𝒥, w933225 δ S' g J := by
        intro 𝒥
        refine Finset.induction_on 𝒥 ?_ ?_
        · intro _
          exact ⟨S, 1, w192889 S, hB, le_rfl, by simp⟩
        · intro J w864376 _ ih2 hc
          obtain ⟨S1, w930011, hs1, hB1, hδ1, hr1⟩ :=
            ih2 (fun J' hJ' => hc J' (Finset.mem_insert_of_mem hJ'))
          obtain ⟨w649985, w344415, w347809, w196474, hrel⟩ := v388482 M T hM fr kill S1 g J hT (w758804 hR hs1) hB1
            (by rw [hc J (Finset.mem_insert_self J w864376)]; exact w170490 hK hs1)
          refine ⟨w649985, max w930011 w196474, w397668 w344415 hs1, w347809, le_max_of_le_left hδ1, ?_⟩
          intro J' hJ'
          rcases Finset.mem_insert.mp hJ' with rfl | hJ'
          · exact w568332 hrel (le_max_right _ _)
          · exact w568332 (w002001 (hr1 J' hJ') w344415) (le_max_left _ _)
      obtain ⟨S', δ, hs', hB', hδ, hr⟩ := step (Finset.univ.powersetCard (k + 1))
        (fun J w513829 => (Finset.mem_powersetCard.mp w513829).2)
      exact ih S' (w758804 hR hs') hB'
        ⟨δ, hδ, fun J w513829 => hr J (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, w513829⟩)⟩
  exact key (Fintype.card M.ι) S hR hB (w211692.w026710.w981683 S g)

end

end w810138.v028199.D
