import P.M72587
import P.M72696
import P.M46725
import P.M57867
import P.M47393

open scoped BigOperators
noncomputable section
namespace w439130.Flat
open w357961 w357961.w560388.w846893 MvPolynomial NumberField v896959 w439130.w906888 w439130.w906888.w735106.v105787

namespace w827106

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem w724425 {ι ι' : Type} (f : ι → ι') :
    ev (w080701.w702044 p) (fun _ : ι => n) (fun l => w317477 p (fun _ : ι' => n) (w080701.w702044 p) (f l)) =
      w385978 (w080701.w702044 p) n f := by
  refine AlgHom.ext fun G => ?_
  rw [← w842953 p (w080701.w702044 p) _ ι ι' n f (w317477 p (fun _ : ι' => n) (w080701.w702044 p)) G, w323136]

theorem w550787 {ι ι' : Type} (f : ι → ι') (h : MvPolynomial ι (w080701.w702044 p)) :
    w385978 (w080701.w702044 p) n f (w199037 p (fun _ : ι => n) (w080701.w702044 p) h) =
      w199037 p (fun _ : ι' => n) (w080701.w702044 p) (rename f h) := by
  have e : (w385978 (w080701.w702044 p) n f).comp (w199037 p (fun _ : ι => n) (w080701.w702044 p)) =
      (w199037 p (fun _ : ι' => n) (w080701.w702044 p)).comp (rename f) :=
    algHom_ext fun l => by
      simp only [AlgHom.comp_apply, rename_X]
      exact w130396 p _ _ _ n f l
  exact DFunLike.congr_fun e h

theorem w563960 {ι ι' : Type} (f : ι → ι') (g : MvPolynomial ι ℤ) :
    w385978 (w080701.w702044 p) n f (w899055 p n g) = w899055 p n (rename f g) := by
  rw [w899055, w899055, w550787, map_rename]

theorem w386344 {ι ι' ι'' : Type} (f : ι → ι') (g : ι' → ι'') (Q : w090445 p n ι) :
    w385978 (w080701.w702044 p) n g (w385978 (w080701.w702044 p) n f Q) = w385978 (w080701.w702044 p) n (g ∘ f) Q := by
  simp only [w385978]
  exact rename_rename _ _ Q

theorem w627969 {ι : Type} (a b : MvPolynomial ι ℤ) : w899055 p n (a * b) = w899055 p n a * w899055 p n b := by
  simp only [w899055, map_mul]

theorem w537160 {ι : Type} (a b : MvPolynomial ι ℤ) : w899055 p n (a - b) = w899055 p n a - w899055 p n b := by
  simp only [w899055, map_sub]

theorem w101407 {ι α : Type} (s : Finset α) (a : α → MvPolynomial ι ℤ) :
    w899055 p n (∑ i ∈ s, a i) = ∑ i ∈ s, w899055 p n (a i) := by
  simp only [w899055, map_sum]

theorem w860551 {ι : Type} (ω : ι → ℝ) :
    (1 : w090445 p n ι) ∈ w271546 p (fun _ : ι => n) (w080701.w702044 p) ω 0 := by
  simpa using w539713 (p := p) (Submodule.zero_mem (w271546 p (fun _ : ι => n) (w080701.w702044 p) ω 0)) 0

theorem w923681 {ι α : Type} (ω : ι → ℝ) (s : Finset α) (Q : α → w090445 p n ι) (γ : α → ℝ)
    (h : ∀ i ∈ s, Q i ∈ w271546 p (fun _ : ι => n) (w080701.w702044 p) ω (γ i)) :
    ∏ i ∈ s, Q i ∈ w271546 p (fun _ : ι => n) (w080701.w702044 p) ω (∑ i ∈ s, γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w860551 (p := p) (n := n) ω
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.sum_insert hb]
    exact w294710 (h b (Finset.mem_insert_self b s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem w688752 (hn : 0 < n) {ι : Type} (ω : ι → ℝ) (γ : ℝ) (g : MvPolynomial ι (w080701.w702044 p))
    (h : ∀ a ∈ g.support, (a.sum fun l m => (m : ℝ) * ω l) ≤ γ) :
    w199037 p (fun _ : ι => n) (w080701.w702044 p) g ∈ w271546 p (fun _ : ι => n) (w080701.w702044 p) ω γ := by
  classical
  rw [g.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [w199037, aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (w739527.w579604 (h a ha) ?_)
  refine w923681 ω a.support _ _ fun l _ => ?_
  have hX := w739527.w786542 (p := p) hn ω l
  rw [w199037, aeval_X] at hX
  exact w539713 hX (a l)

theorem w413573 {ι : Type} (A : Submodule (w080701.w702044 p) (w090445 p n ι)) {a b c : ℝ} {x y : w090445 p n ι}
    (hx : x ∈ A * w271546 p (fun _ : ι => n) (w080701.w702044 p) 1 a) (hy : y ∈ w271546 p (fun _ : ι => n) (w080701.w702044 p) 1 b)
    (hab : a + b ≤ c) : x * y ∈ A * w271546 p (fun _ : ι => n) (w080701.w702044 p) 1 c := by
  have h := Submodule.mul_mem_mul hx hy
  rw [mul_assoc] at h
  exact Submodule.mul_le.2 (fun u hu v w573381 => Submodule.mul_mem_mul hu
    (Submodule.mul_le.2 (fun u' hu' v' hv' => w739527.w579604 hab (w294710 hu' hv')) w573381)) h

theorem w304678 {ι κ : Type} {k k' : ℕ} (hk : k ≤ k') (r : w300491 p κ (w090445 p n ι)) :
    w783971 p (w080701.w702044 p) n k r ≤ w783971 p (w080701.w702044 p) n k' r :=
  Submodule.map_mono (inf_le_inf_left _ fun _ hQ => w739527.w579604 (by exact_mod_cast hk) hQ)

theorem w081612 {A Φ Ψ : Type} [CommRing A] [Fintype Φ] (use : Φ → Finset Ψ) (M β P : A) (B L D : Φ → A)
    (μ Y R r : Φ → Ψ → A) (hD : ∀ f, D f = L f * P - ∑ ψ ∈ use f, μ f ψ * R f ψ)
    (hr : ∀ f, ∀ ψ ∈ use f, r f ψ = β * Y f ψ - B f * μ f ψ) :
    M * (∑ f, B f * L f) * P = M * ∑ f, B f * D f - ∑ f, ∑ ψ ∈ use f, r f ψ * (M * R f ψ) +
      β * (M * ∑ f, ∑ ψ ∈ use f, Y f ψ * R f ψ) := by
  have hf : ∀ f, M * (B f * L f) * P = M * (B f * D f) - ∑ ψ ∈ use f, r f ψ * (M * R f ψ) +
      β * (M * ∑ ψ ∈ use f, Y f ψ * R f ψ) := by
    intro f
    have hs : ∑ ψ ∈ use f, r f ψ * (M * R f ψ) =
        β * (M * ∑ ψ ∈ use f, Y f ψ * R f ψ) - M * (B f * ∑ ψ ∈ use f, μ f ψ * R f ψ) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun ψ hψ => by rw [hr f ψ hψ]; ring
    rw [hs, hD]
    ring
  calc M * (∑ f, B f * L f) * P = ∑ f, M * (B f * L f) * P := by rw [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ f, (M * (B f * D f) - ∑ ψ ∈ use f, r f ψ * (M * R f ψ) + β * (M * ∑ ψ ∈ use f, Y f ψ * R f ψ)) :=
      Finset.sum_congr rfl fun f _ => hf f
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]

end w827106

open w827106 in
theorem w638819 : w214927 := by
  intro w986768 F _ _ ι κ Φ Ψ _ p _ n k k' G W j c x u e τ γ t h hn hk ht hu0 he0 w528902 w642605 w616357 w115762 w195085 hh
  classical
  have w578897 : 1 ≤ k' := by omega
  have h0 := w986768 p n k ι (w205062 ι Φ Ψ) κ _ (Sum.inl ∘ Sum.inl) (Sum.inl ∘ Sum.inl) c.ρ
    (w174354 c.ρ c.Λ c.μ c.use x j) (x 0) (fun _ => Sum.inl (Sum.inl (x 0))) (fun _ => 1) τ γ
    (fun i => by simp only [Function.comp_apply, w174354, w782342, rename_rename]) rfl rfl
  have h1 := w986768 p n k' (Ext ι Φ Ψ) (w205062 ι Φ Ψ) (κ ⊕ Unit ⊕ Φ × Ψ × Bool) _ Sum.inl Sum.inl
    (w782342 c.ρ c.Λ c.μ c.use) (w174354 c.ρ c.Λ c.μ c.use x j) (Sum.inr (Sum.inl 0)) u e τ γ
    (fun i => rfl) hu0 he0
  dsimp only at h0 h1
  rw [w724425 (Sum.inl ∘ Sum.inl)] at h0
  rw [w724425 Sum.inl] at h1
  obtain ⟨w499321, -, w842001, -⟩ := h0
  obtain ⟨-, -, -, w499839⟩ := h1
  rw [w528902] at w499839
  have hb1 : ∀ a : w205062 ι Φ Ψ, w899055 p n (X a) ∈ w271546 p (fun _ : w205062 ι Φ Ψ => n) (w080701.w702044 p) 1 1 :=
    fun a => by rw [w899055, map_X]; exact w739527.w786542 hn 1 a
  have w532975 : ∀ a : w205062 ι Φ Ψ, w899055 p n (X a) ∈ w271546 p (fun _ : w205062 ι Φ Ψ => n) (w080701.w702044 p) τ (τ a) :=
    fun a => by rw [w899055, map_X]; exact w739527.w786542 hn τ a
  have hΛ : ∀ f, w899055 p n (c.Λ f) ∈ w271546 p (fun _ : ι => n) (w080701.w702044 p) 1 k ⊓
      w271546 p (fun _ : ι => n) (w080701.w702044 p) (fun l => (c.w l : ℝ)) (c.lam f) := by
    intro f
    obtain ⟨⟨w795580, -, hw, -⟩, -, -⟩ := c.lead f
    refine Submodule.mem_inf.2 ⟨w688752 hn _ _ _ fun a ha => ?_, w688752 hn _ _ _ fun a ha => ?_⟩
    · have ha' := support_map_subset _ _ ha
      have e : (a.sum fun l m => (m : ℝ) * (1 : ι → ℝ) l) = ((a.sum fun _ m => m : ℕ) : ℝ) := by
        simp [Finsupp.sum]
      rw [e]
      exact_mod_cast (le_totalDegree ha').trans w795580
    · have ha' := support_map_subset _ _ ha
      have hwa := hw (mem_support_iff.1 ha')
      have e : (a.sum fun l m => (m : ℝ) * (c.w l : ℝ)) = ((Finsupp.weight c.w a : ℕ) : ℝ) := by
        simp [Finsupp.weight_apply, Finsupp.sum]
      rw [e, hwa]
  have w831488 : ∀ f, w899055 p n (rename (Sum.inl ∘ Sum.inl : ι → w205062 ι Φ Ψ) (c.Λ f)) ∈
      w271546 p (fun _ : w205062 ι Φ Ψ => n) (w080701.w702044 p) 1 k := fun f => by
    rw [← w563960]
    exact w842001 _ _ (Submodule.mem_inf.1 (hΛ f)).1
  have w180936 : ∀ f, w899055 p n (rename (Sum.inl ∘ Sum.inl : ι → w205062 ι Φ Ψ) (c.Λ f)) ∈
      w271546 p (fun _ : w205062 ι Φ Ψ => n) (w080701.w702044 p) τ (t * c.lam f) := fun f => by
    rw [← w563960]
    exact (w257237 p (w080701.w702044 p) ι (w205062 ι Φ Ψ) n (Sum.inl ∘ Sum.inl) (fun l => (c.w l : ℝ)) τ t (c.lam f) ht
      (fun l => by rw [Function.comp_apply, w642605, mul_comm])).1
      (Submodule.mem_map_of_mem (Submodule.mem_inf.1 (hΛ f)).2)
  have w976298 : w899055 p n (omega (Ψ := Ψ) c.Λ) = w899055 p n (X (.inl (.inr (.inl 1)))) *
      ∑ f, w899055 p n (X (.inr (.inr f))) * w899055 p n (rename (Sum.inl ∘ Sum.inl : ι → w205062 ι Φ Ψ) (c.Λ f)) := by
    rw [omega, w627969, w101407]
    simp only [w627969]
  have w225238 : w899055 p n (omega (Ψ := Ψ) c.Λ) ∈ w271546 p (fun _ : w205062 ι Φ Ψ => n) (w080701.w702044 p) 1 (2 * k + 2 : ℕ) := by
    rw [w976298]
    refine w739527.w579604 ?_ (w294710 (hb1 _) (Submodule.sum_mem _ fun f _ => w294710 (hb1 _) (w831488 f)))
    push_cast
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    linarith
  have w286565 : w899055 p n (omega (Ψ := Ψ) c.Λ) ∈ w271546 p (fun _ : w205062 ι Φ Ψ => n) (w080701.w702044 p) τ ((W + 1) * t) := by
    rw [w976298]
    have w220495 : ∀ f, w899055 p n (X (.inr (.inr f))) * w899055 p n (rename (Sum.inl ∘ Sum.inl : ι → w205062 ι Φ Ψ) (c.Λ f)) ∈
        w271546 p (fun _ : w205062 ι Φ Ψ => n) (w080701.w702044 p) τ (W * t) := fun f =>
      w739527.w579604 (le_of_eq (by ring)) (w294710 (w739527.w579604 (w195085 f) (w532975 _)) (w180936 f))
    refine w739527.w579604 (le_of_eq ?_) (w294710 (w532975 _) (Submodule.sum_mem _ fun f _ => w220495 f))
    rw [w616357]
    ring
  refine ⟨Submodule.mem_inf.2 ⟨w225238, w286565⟩, ?_⟩
  set T := w783971 p (w080701.w702044 p) n k' (fun i => symbol p n (w174354 c.ρ c.Λ c.μ c.use x j i)) ⊔
    w793878 p n k' (fun i => map (Int.castRingHom (v608917 p)) (w174354 c.ρ c.Λ c.μ c.use x j i)) u e τ γ 1
  have w036682 : ∀ P, c.w779492 p P → w899055 p n (omega (Ψ := Ψ) c.Λ) * w385978 (w080701.w702044 p) n
      (Sum.inl ∘ Sum.inl : ι → w205062 ι Φ Ψ) P ∈ T * w271546 p (fun _ : w205062 ι Φ Ψ => n) (w080701.w702044 p) 1 ((k : ℝ) + 2) := by
    intro P hP
    obtain ⟨R, hN, w875168, w914978⟩ := w526458 p n k k' G c.E ι κ Φ Ψ c.w c.ρ c.Λ c.lam c.μ c.mu c.use
      (τ ∘ Sum.inl) t P hn hk ht (fun l => w642605 l) w616357 (fun f ψ => w115762 f ψ) hP.1 hP.2
    have hN1 := w499839 _ hN
    have w162541 : w385978 (w080701.w702044 p) n (Sum.inl : Ext ι Φ Ψ → w205062 ι Φ Ψ)
        (w899055 p n (X (.inr (.inl 1))) * ∑ f, ∑ ψ ∈ c.use f, w899055 p n (X (.inr (.inr (.inr (f, ψ, false))))) *
          v973109 p n (R f ψ)) =
        w899055 p n (X (.inl (.inr (.inl 1)))) * ∑ f, ∑ ψ ∈ c.use f,
          w899055 p n (X (.inl (.inr (.inr (.inr (f, ψ, false)))))) *
            w385978 (w080701.w702044 p) n (Sum.inl ∘ Sum.inl : ι → w205062 ι Φ Ψ) (R f ψ) := by
      simp only [map_mul, map_sum, w563960, rename_X, w739527.v843847, w386344]
    have hD : ∀ f, w385978 (w080701.w702044 p) n (Sum.inl ∘ Sum.inl : ι → w205062 ι Φ Ψ)
        (w899055 p n (c.Λ f) * P - ∑ ψ ∈ c.use f, w899055 p n (c.μ f ψ) * R f ψ) =
        w899055 p n (rename (Sum.inl ∘ Sum.inl : ι → w205062 ι Φ Ψ) (c.Λ f)) *
          w385978 (w080701.w702044 p) n (Sum.inl ∘ Sum.inl : ι → w205062 ι Φ Ψ) P -
        ∑ ψ ∈ c.use f, w899055 p n (rename (Sum.inl ∘ Sum.inl : ι → w205062 ι Φ Ψ) (c.μ f ψ)) *
          w385978 (w080701.w702044 p) n (Sum.inl ∘ Sum.inl : ι → w205062 ι Φ Ψ) (R f ψ) := by
      intro f
      simp only [map_sub, map_mul, map_sum, w563960]
    have hr : ∀ f, ∀ ψ ∈ c.use f, w899055 p n (w174354 c.ρ c.Λ c.μ c.use x j (.inr (.inr (f, ψ)))) =
        w899055 p n (X (.inr (.inl 4))) * w899055 p n (X (.inl (.inr (.inr (.inr (f, ψ, false)))))) -
          w899055 p n (X (.inr (.inr f))) * w899055 p n (rename (Sum.inl ∘ Sum.inl : ι → w205062 ι Φ Ψ) (c.μ f ψ)) := by
      intro f ψ hψ
      simp only [w174354, if_pos hψ, w537160, w627969]
    rw [w976298, w081612 (c.use) _ _ _ _ _ _ _ _ _ (fun f ψ => w899055 p n (w174354 c.ρ c.Λ c.μ c.use x j (.inr (.inr (f, ψ)))))
      hD hr, ← w162541]
    have w365328 : w783971 p (w080701.w702044 p) n k (fun i => symbol p n (w174354 c.ρ c.Λ c.μ c.use x j i)) ≤ T :=
      (w304678 (by omega) _).trans le_sup_left
    refine add_mem (sub_mem ?_ ?_) ?_
    · rw [Finset.mul_sum]
      refine Submodule.sum_mem _ fun f _ => ?_
      have hx := w499321 _ (w875168 f)
      have hx' : _ ∈ T * w271546 p (fun _ : w205062 ι Φ Ψ => n) (w080701.w702044 p) 1 k :=
        Submodule.mul_le.2 (fun a ha b hb => Submodule.mul_mem_mul (w365328 ha) hb) hx
      rw [show ∀ a b d : w090445 p n (w205062 ι Φ Ψ), a * (b * d) = d * (a * b) from fun a b d => by ring]
      exact w413573 T hx' (w294710 (hb1 _) (hb1 _)) (by norm_num)
    · refine Submodule.sum_mem _ fun f _ => Submodule.sum_mem _ fun ψ hψ => ?_
      refine Submodule.mul_mem_mul (Submodule.mem_sup_left (w739527.w762274 hn k' w578897 _ _)) ?_
      exact w739527.w579604 (by linarith) (w294710 (hb1 _) (w842001 _ _ (w914978 f ψ hψ)))
    · rw [mul_comm (w899055 p n (X (Sum.inr (Sum.inl 4)) : MvPolynomial (w205062 ι Φ Ψ) ℤ))]
      exact Submodule.mul_mem_mul (Submodule.mem_sup_right hN1) (w739527.w579604 (by
        have : (0 : ℝ) ≤ k := k.cast_nonneg
        linarith) (hb1 _))
  have w640775 : w199037 p (fun _ : w205062 ι Φ Ψ => n) (w080701.w702044 p) (rename ![.inl (.inl (x 0)), .inl (.inl (x 1))] h) =
      w385978 (w080701.w702044 p) n (Sum.inl ∘ Sum.inl : ι → w205062 ι Φ Ψ) (w199037 p (fun _ : ι => n) (w080701.w702044 p) (rename x h)) := by
    have hx : (![.inl (.inl (x 0)), .inl (.inl (x 1))] : Fin 2 → w205062 ι Φ Ψ) = (Sum.inl ∘ Sum.inl) ∘ x := by
      funext i
      fin_cases i <;> rfl
    rw [w550787, rename_rename, hx]
  rw [w640775]
  suffices hS : ∀ y ∈ Submodule.span (w080701.w702044 p) {P | c.w779492 p P} * w271546 p (fun _ : ι => n) (w080701.w702044 p) 1 k,
      w899055 p n (omega (Ψ := Ψ) c.Λ) * w385978 (w080701.w702044 p) n (Sum.inl ∘ Sum.inl : ι → w205062 ι Φ Ψ) y ∈
        T * w271546 p (fun _ : w205062 ι Φ Ψ => n) (w080701.w702044 p) 1 (2 * k + 2 : ℕ) from hS _ hh
  intro y hy
  refine Submodule.mul_induction_on hy (fun m hm q hq => ?_) (fun a b ha hb => by rw [map_add, mul_add]; exact add_mem ha hb)
  refine Submodule.span_induction (p := fun m _ => w899055 p n (omega (Ψ := Ψ) c.Λ) *
      w385978 (w080701.w702044 p) n (Sum.inl ∘ Sum.inl : ι → w205062 ι Φ Ψ) (m * q) ∈
        T * w271546 p (fun _ : w205062 ι Φ Ψ => n) (w080701.w702044 p) 1 (2 * k + 2 : ℕ))
    (fun P hP => ?_) (by simp) (fun a b _ _ ha hb => by rw [add_mul, map_add, mul_add]; exact add_mem ha hb)
    (fun r a _ ha => by rw [smul_mul_assoc, map_smul, mul_smul_comm]; exact Submodule.smul_mem _ r ha) hm
  rw [map_mul, ← mul_assoc]
  exact w413573 T (w036682 P hP) (w842001 _ _ hq) (by push_cast; linarith)

end w439130.Flat
