import P.M58197

set_option autoImplicit false
noncomputable section
namespace w175273.G
open Matrix MvPolynomial Filter Topology Set
open w581521.G (w706111 w502732 w314632 w466859 w513583 w596902 hom w489201 w130823 w300128 w007236 w072893)
open w810138.F (w357546 v343061 w255389 v246913)
open w174642.w484517 (w964983)
variable {N : Type} [Fintype N] [DecidableEq N]

def w914363 {m : ℕ} (c : Option (Fin m) × Option (Fin m) → Matrix N N ℂ) (η : Fin m → ℂ) : Matrix N N ℂ :=
  ∑ a, (a.1.elim 1 η * a.2.elim 1 η) • c a
theorem w744084 {m : ℕ} (H : Matrix N N ℂ) (l : Option (Fin m) × Option (Fin m) → Matrix N N ℂ) (η : Fin m → ℂ) :
    w914363 (fun a => H * l a) η = H * w914363 l η := by simp only [w914363, Finset.mul_sum, mul_smul_comm]

abbrev w421579 (σ N : Type) (m : ℕ) := (σ ⊕ (Option (Fin m) × Option (Fin m)) × N × N) ⊕ Fin m ⊕ N × N
def w277309 {σ R : Type} [CommRing R] {m : ℕ} (z : w421579 σ N m → R) : Matrix N N R :=
  ∑ a : Option (Fin m) × Option (Fin m), ((a.1.elim 1 fun i => z (.inr (.inl i))) * a.2.elim 1 fun i => z (.inr (.inl i))) •
    of fun p q => z (.inl (.inr (a, p, q)))
def w091238 {κ σ : Type} (e : κ → σ) (m : ℕ) (I : Ideal (MvPolynomial κ ℂ)) (π ε : Matrix N N ℂ) : Set (w421579 σ N m → ℂ) :=
  {z | z ∘ Sum.inl ∘ Sum.inl ∘ e ∈ zeroLocus ℂ I ∧ ((1 - π) * w277309 z = 0 ∧ w277309 z * (of fun p q => z (.inr (.inr (p, q)))) = π) ∧
    ε * w277309 z = w277309 z * ε}
theorem w678892 {κ σ : Type} (e₀ : κ → σ) (m : ℕ) (I : Ideal (MvPolynomial κ ℂ)) (π ε : Matrix N N ℂ) :
    ∃ 𝓔 : Set (MvPolynomial (w421579 σ N m) ℂ), ∀ z, (∀ f ∈ 𝓔, eval z f = 0) ↔ z ∈ w091238 e₀ m I π ε := by
  let P := MvPolynomial (w421579 σ N m) ℂ
  refine ⟨rename (Sum.inl ∘ Sum.inl ∘ e₀) '' I ∪ (((range fun p : N × N => ((1 - π).map C * w277309 X : Matrix N N P) p.1 p.2) ∪
    range fun p : N × N => (w277309 X * (of fun p q => X (.inr (.inr (p, q)))) - π.map C : Matrix N N P) p.1 p.2) ∪
    range fun p : N × N => (ε.map C * w277309 X - w277309 X * ε.map C : Matrix N N P) p.1 p.2), fun z => ?_⟩
  have e : ∀ p q, eval z (w277309 X p q) = w277309 z p q := fun p q => by
    simp only [w277309, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, of_apply, eval_X]
    exact Finset.sum_congr rfl fun ⟨a, a'⟩ _ => by cases a <;> cases a' <;> simp
  simp only [mem_union, or_imp, forall_and, forall_mem_image, forall_mem_range, Prod.forall, eval_rename, Matrix.sub_apply π,
    Matrix.mul_apply, Matrix.sub_apply (_ * _), map_sub, map_sum, map_mul, e, map_apply, eval_C, of_apply, eval_X, sub_eq_zero]
  exact and_congr Iff.rfl (and_congr (and_congr Matrix.ext_iff Matrix.ext_iff) Matrix.ext_iff)

def w353116 {κ ν : Type} (x : κ → ℂ) (H : Matrix N N ℂ) (l : ν → Matrix N N ℂ) : κ ⊕ ν × N × N → ℂ :=
  Sum.elim x fun p => (H * l p.1) p.2.1 p.2.2
theorem w016158 {κ σ : Type} {e : κ → σ} {m : ℕ} {I : Ideal (MvPolynomial κ ℂ)} {π ε H : Matrix N N ℂ} {x : σ → ℂ} {l}
    {r : Fin m ⊕ N × N → ℂ} : Sum.elim (w353116 x H l) r ∈ w091238 e m I π ε ↔ x ∘ e ∈ zeroLocus ℂ I ∧
      ((1 - π) * (H * w914363 l fun i => r (.inl i)) = 0 ∧ (H * w914363 l fun i => r (.inl i)) * (of fun p q => r (.inr (p, q))) = π) ∧
      ε * (H * w914363 l fun i => r (.inl i)) = (H * w914363 l fun i => r (.inl i)) * ε := by
  rw [← w744084]; rfl
theorem w382937 {H π p : Matrix N N ℂ} (d : H.det ≠ 0) (w838305 : π * H * p = H * p) (w862646 : p * H⁻¹ * π = H⁻¹ * π) (Q u : Matrix N N ℂ) :
    ((1 - π) * (H * Q) = 0 ∧ H * Q * u = π → (1 - p) * Q = 0 ∧ ∃ u, Q * u = p) ∧
      ((1 - p) * Q = 0 ∧ Q * u * p = p → (1 - π) * (H * Q) = 0 ∧ H * Q * (u * H⁻¹ * π) = π) := by
  have cn := fun A : Matrix N N ℂ => nonsing_inv_mul_cancel_left H A d.isUnit
  simp only [sub_mul, one_mul, sub_eq_zero]
  refine ⟨fun ⟨w020316, w209388⟩ => ⟨?_, u * (H * p), (cn _).symm.trans ?_⟩, fun ⟨w087246, w105579⟩ => ⟨?_, ?_⟩⟩
  · have e : Q = H⁻¹ * π * (H * Q) := by rw [mul_assoc, ← w020316, cn]
    calc Q = H⁻¹ * π * (H * Q) := e
      _ = p * (H⁻¹ * π * (H * Q)) := by rw [← mul_assoc p, ← mul_assoc p, w862646]
      _ = p * Q := by rw [← e]
  · rw [show H * (Q * (u * (H * p))) = H * Q * u * H * p by simp only [mul_assoc], w209388, w838305, cn]
  · calc H * Q = H * p * Q := by rw [mul_assoc, ← w087246]
      _ = π * H * p * Q := by rw [w838305]
      _ = π * (H * Q) := by rw [mul_assoc, ← w087246, mul_assoc]
  · calc H * Q * (u * H⁻¹ * π) = H * Q * (u * (p * H⁻¹ * π)) := by rw [w862646, mul_assoc u]
      _ = H * (Q * u * p * H⁻¹ * π) := by simp only [mul_assoc]
      _ = π := by rw [w105579, w862646, mul_nonsing_inv_cancel_left _ _ d.isUnit]

theorem w799364 {ι κ μ : Type} (ν : Type) [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] {Ω : Set (ι → ℂ)}
    {x : (ι → ℂ) → κ → ℂ} {H : (ι → ℂ) → Matrix N N ℂ} {w946805 : μ → (ι → ℂ) → ι → ℂ} {a : μ → κ → MvPolynomial κ ℂ}
    {B : μ → Matrix N N (MvPolynomial κ ℂ)} (op : IsOpen Ω)
    (on : ∀ z, (∀ f, (∀ v ∈ Ω, eval (x v) f = 0) → eval z f = 0) → ∃ v ∈ Ω, x v = z)
    (g : ∀ v ∈ Ω, (∀ o, AnalyticAt ℂ (fun v => x v o) v) ∧ (H v).det ≠ 0 ∧ (∀ p q, AnalyticAt ℂ (fun v => H v p q) v) ∧
      (∀ z, ∃ r : μ → ℂ, z = ∑ k, r k • w946805 k v) ∧ ∀ k, AnalyticAt ℂ (w946805 k) v ∧
        (∀ o, fderiv ℂ (fun v => x v o) v (w946805 k v) = eval (x v) (a k o)) ∧
        ∀ p q, fderiv ℂ (fun v => H v p q) v (w946805 k v) = ((B k).map (eval (x v)) * H v) p q) :
    ∃ a', w502732 Ω (fun (l : ν → Matrix N N ℂ) v => w353116 (x v) (H v) l) w946805 a' := by
  have w464246 : ∀ l : ν → Matrix N N ℂ, ∀ v ∈ Ω, ∀ i, AnalyticAt ℂ (fun v => w353116 (x v) (H v) l i) v := fun l v u => by
    rintro (o | p)
    exacts [(g v u).1 o, w964983.mul (g v u).2.2.1 (w964983.const _) _ _]
  refine ⟨fun k => Sum.elim (fun o => rename Sum.inl (a k o)) fun p => ∑ r, rename Sum.inl (B k p.2.1 r) * X (.inr (p.1, r, p.2.2)),
    op, ⟨fun l v u => analyticAt_pi_iff.2 (w464246 l v u), fun k v u => ((g v u).2.2.2.2 k).1⟩, fun v u => (g v u).2.2.2.1,
    fun l k v u => ?_, fun z u => ?_⟩
  · obtain ⟨-, -, x1, -, w838305⟩ := g v u
    rw [fderiv_pi fun i => (w464246 l v u i).differentiableAt]
    funext i
    rcases i with o | p
    · exact ((w838305 k).2.1 o).trans (w130823 _ _ _).symm
    · refine (DFunLike.congr_fun (HasFDerivAt.fun_sum (u := Finset.univ) fun r _ =>
        (x1 p.2.1 r).differentiableAt.hasFDerivAt.mul_const (l p.1 r p.2.2)).fderiv (w946805 k v)).trans ?_
      simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, (w838305 k).2.2, Sum.elim_inr,
        map_sum, map_mul, w353116, w130823, eval_X, mul_comm (l p.1 _ _)]
      exact congrFun (congrFun (Matrix.mul_assoc ((B k).map (eval (x v))) (H v) (l p.1)) p.2.1) p.2.2
  · obtain ⟨v, w223984, w501625⟩ := on (z ∘ Sum.inl) fun f y => (eval_rename Sum.inl z f).symm.trans (u (rename Sum.inl f)
      fun l v m => (w130823 _ _ _).trans (y v m))
    refine ⟨fun a => (H v)⁻¹ * of fun p q => z (.inr (a, p, q)), v, w223984, funext ?_⟩
    rintro (o | p)
    exacts [congrFun w501625 o, congrFun (congrFun (mul_nonsing_inv_cancel_left _ _ (g v w223984).2.1.isUnit) _) _]

def w408743 (p ε Q : Matrix N N ℂ) : Prop := ((1 - p) * Q = 0 ∧ ∃ u, Q * u = p) ∧ ε * Q = Q * ε
def w151962 {ι κ : Type} [Fintype ι] (O : Set (ι → ℂ)) (y : (ι → ℂ) → κ → ℂ) (p : (ι → ℂ) → Matrix N N ℂ) (π ε : Matrix N N ℂ) : Prop :=
  IsOpen O ∧ ∃ (σ : Type) (_ : Fintype σ) (e : κ → σ) (x : (ι → ℂ) → σ → ℂ) (H : (ι → ℂ) → Matrix N N ℂ) (w946805 : ι → (ι → ℂ) → ι → ℂ)
    (a : ι → σ → MvPolynomial σ ℂ) (B : ι → Matrix N N (MvPolynomial σ ℂ)),
    (∀ z, (∀ f, (∀ v ∈ O, eval (x v) f = 0) → eval z f = 0) → ∃ v ∈ O, x v = z) ∧ ∀ v ∈ O,
    (x v ∘ e = y v ∧ π * H v * p v = H v * p v ∧ p v * (H v)⁻¹ * π = (H v)⁻¹ * π ∧ ε * H v = H v * ε) ∧
      (∀ o, AnalyticAt ℂ (fun v => x v o) v) ∧ (H v).det ≠ 0 ∧ (∀ p q, AnalyticAt ℂ (fun v => H v p q) v) ∧
      (∀ z, ∃ r : ι → ℂ, z = ∑ k, r k • w946805 k v) ∧ ∀ k, AnalyticAt ℂ (w946805 k) v ∧
        (∀ o, fderiv ℂ (fun v => x v o) v (w946805 k v) = eval (x v) (a k o)) ∧
        ∀ p q, fderiv ℂ (fun v => H v p q) v (w946805 k v) = ((B k).map (eval (x v)) * H v) p q

set_option maxHeartbeats 800000 in
theorem w525381 (w456038 : w810138.F.v575289) (w475049 : w810138.F.v952115) (w595371 : w810138.F.w738794) (n1 : w810138.F.w966260) (t1 : w810138.w240694) (w999659 : w706111) {A κ Λ ι : Type} [Fintype κ]
    [Fintype ι] [Countable Λ] {𝒳 : Set A} {θ : A → κ → ℂ} {𝒯} {w930344 : Set A → Prop} {w496948 : Λ → A → Prop} {ws : Λ → A → Set A}
    {w059429 : Set A → Set A} {Ω : Set (ι → ℂ)} {pt : (ι → ℂ) → A} {pl : A → Matrix N N ℂ} {π ε : Matrix N N ℂ} {mU : Λ → ℕ}
    (w097175 : w810138.F.v827334 𝒳 θ 𝒯) (w328628 : ∀ S, w930344 S ↔ ∃ U y, w496948 U y ∧ S = w059429 (ws U y)) (s0 : w810138.F.w755641 𝒳 (w357546 θ) w930344)
    (w511153 : ∀ W (𝒞 : Set (Set A)), w810138.F.w989219 𝒳 (w357546 θ) W → 𝒞.Countable → (∀ Z ∈ 𝒞, w810138.F.v556251 𝒳 (w357546 θ) Z) → W ⊆ ⋃₀ 𝒞 →
      ∃ Z ∈ 𝒞, W ⊆ Z)
    (alg : ∀ U y, w496948 U y → w810138.F.w989219 𝒳 (w357546 θ) (w059429 (ws U y)) ∧ w810138.F.dim 𝒳 (w357546 θ) (w059429 (ws U y)) = mU U)
    (rel : ∀ c₀ U, ∃ 𝓡 : Finset (MvPolynomial (κ ⊕ κ) ℂ), ∀ p ∈ 𝒳, ∀ q ∈ 𝒳, θ p c₀ ≠ 0 → θ q c₀ ≠ 0 →
      ((∀ f ∈ 𝓡, eval (Sum.elim (v343061 θ c₀ p) (v343061 θ c₀ q)) f = 0) ↔ ∃ y, w496948 U y ∧ p ∈ w059429 {y} ∧ q ∈ w059429 (ws U y)))
    (bot : ∃ U, ∀ y ∈ 𝒳, w496948 U y ∧ ∀ z ∈ w059429 (ws U y), z ∈ 𝒳 ∧ w810138.w478944 (θ y) (θ z)) (w415444 : ∀ S, S ⊆ w059429 S)
    (w361913 : ∀ U p, {y | w496948 U y ∧ p ∈ w059429 {y}}.Countable) (w813080 : IsOpen Ω) (mem : ∀ v ∈ Ω, pt v ∈ 𝒳)
    (w731638 : ∀ i, AnalyticOnNhd ℂ (fun v => θ (pt v) i) Ω)
    (w656176 : ∀ y₁ ∈ 𝒳, ∃ (c₀ : κ) (k : ℕ) (h : MvPolynomial κ ℂ), h.IsHomogeneous k ∧ eval (θ y₁) h ≠ 0 ∧
      (∀ y ∈ 𝒳, eval (θ y) h ≠ 0 → θ y c₀ ≠ 0) ∧ ∃ 𝒪 : Set (Set (ι → ℂ)), 𝒪.Finite ∧
      (∀ v ∈ Ω, eval (θ (pt v)) h ≠ 0 → ∃ O ∈ 𝒪, v ∈ O) ∧ ∀ O ∈ 𝒪, (∀ v ∈ O, v ∈ Ω ∧ θ (pt v) c₀ ≠ 0) ∧
        w151962 O (fun v => v343061 θ c₀ (pt v)) (fun v => pl (pt v)) π ε)
    (sec : ∀ W W' c₀ U y, w810138.F.w989219 𝒳 (w357546 θ) W → w810138.F.v556251 𝒳 (w357546 θ) W' → ¬ W ⊆ W' → (∀ x ∈ 𝒳, x ∉ W' → θ x c₀ ≠ 0) →
      w496948 U y → W ⊆ w059429 (ws U y) → ∃ (l : Option (Fin (mU U)) × Option (Fin (mU U)) → Matrix N N ℂ) (j : Fin (w810138.F.dim 𝒳 (w357546 θ) W) → κ)
      (s : (Fin (w810138.F.dim 𝒳 (w357546 θ) W) → ℂ) → ι → ℂ) (η : _ → Fin (mU U) → ℂ) (R : _ → Matrix N N ℂ),
      (∀ x ∈ 𝒳, ∀ z, w408743 (pl x) ε (w914363 l z) → x ∈ w059429 (ws U y)) ∧ (AnalyticAt ℂ s 0 ∧ AnalyticAt ℂ η 0 ∧ w964983 R 0) ∧ s 0 ∈ Ω ∧
      pt (s 0) ∉ W' ∧ ∀ᶠ τ in 𝓝 0, (pt (s τ) ∈ W ∧ ((1 - pl (pt (s τ))) * w914363 l (η τ) = 0 ∧ w914363 l (η τ) * R τ * pl (pt (s τ)) = pl (pt (s τ))) ∧
        ε * w914363 l (η τ) = w914363 l (η τ) * ε) ∧ ∀ i, v343061 θ c₀ (pt (s τ)) (j i) = v343061 θ c₀ (pt (s 0)) (j i) + τ i)
    (as : ∀ c₀ (β : ℂ → ι → ℂ) (Q : ℂ → Matrix N N ℂ) a, w810138.w750543 β → w810138.w750543 (w810138.w536605 Q) → w810138.w890648 a (w810138.w536605 Q) →
      (∀ t ∈ Metric.ball (0 : ℂ) 1, (β t ∈ Ω ∧ θ (pt (β t)) c₀ ≠ 0) ∧ w408743 (pl (pt (β t))) ε (Q t)) →
      (∃ t ∈ Metric.ball (0 : ℂ) 1, pt (β t) ≠ pt (β 0)) → ∃ U, w496948 U (pt (β 0)) ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, pt (β t) ∈ ws U (pt (β 0))) ∧
        ∀ b, w810138.w890648 b (fun t => v343061 θ c₀ (pt (β t))) → mU U + 1 ≤ a + b)
    {V} (hV : w810138.F.w989219 𝒳 (w357546 θ) V) : ∃ 𝒰 : Set Λ, 𝒰.Finite ∧ ∀ W, w810138.F.w061664 𝒳 (w357546 θ) w930344 V W → ∃ U ∈ 𝒰, ∃ y, w496948 U y ∧
      IsLeast {S | w930344 S ∧ W ⊆ S} (w059429 (ws U y)) := by
  classical
  obtain rfl : w930344 = fun S => ∃ U y, w496948 U y ∧ S = w059429 (ws U y) := _root_.funext fun S => propext (w328628 S)
  set w930344 := fun S => ∃ U y, w496948 U y ∧ S = w059429 (ws U y)
  obtain ⟨hN, w595371⟩ := w595371 _ _ _ _ _ w097175
  obtain ⟨w674330, w399631, w514551, w532452, w760360⟩ := n1 _ _ _ hN
  have w986635 : ∀ {Z}, w810138.F.v556251 𝒳 (w357546 θ) Z → Z ⊆ 𝒳 := fun ⟨_, _, e⟩ _ u => (e.subset u).1
  have w733844 : ∀ {k} {P : MvPolynomial κ ℂ}, P.IsHomogeneous k → w810138.F.v556251 𝒳 (w357546 θ) {y ∈ 𝒳 | eval (θ y) P = 0} :=
    fun {k P} h => ⟨{fun y => eval (θ y) P}, singleton_subset_iff.2 ⟨k, P, h, fun _ => trivial, rfl⟩, by simp⟩
  have w309973 : ∀ {W S}, IsLeast {S | w930344 S ∧ W ⊆ S} S → w810138.F.w316019 𝒳 (w357546 θ) w930344 W =
      (w810138.F.dim 𝒳 (w357546 θ) S : ℤ) - w810138.F.dim 𝒳 (w357546 θ) W := fun {W S} h => congrArg (fun k : ℕ => (k : ℤ) - w810138.F.dim 𝒳 (w357546 θ) W)
    (IsLeast.csInf_eq ⟨⟨S, h.1.1, h.1.2, rfl⟩, by rintro _ ⟨T, u, v, rfl⟩; exact w532452 _ _ (h.2 ⟨u, v⟩)⟩)
  have dl : ∀ {W S}, w930344 S → W ⊆ S → w810138.F.w316019 𝒳 (w357546 θ) w930344 W ≤
      (w810138.F.dim 𝒳 (w357546 θ) S : ℤ) - w810138.F.dim 𝒳 (w357546 θ) W := fun {W S} u v =>
    sub_le_sub_right (Int.ofNat_le.2 (Nat.sInf_le (by exact ⟨S, u, v, rfl⟩))) _
  have w124154 : ∀ {W S}, w810138.F.w989219 𝒳 (w357546 θ) W → w810138.F.w989219 𝒳 (w357546 θ) S → W ⊆ S →
      w810138.F.dim 𝒳 (w357546 θ) S ≤ w810138.F.dim 𝒳 (w357546 θ) W → W = S := fun {W S} u v x y =>
    by_contra fun n => ((w760360 W u).2 S v (x.ssubset_of_ne n)).not_ge y
  obtain ⟨U₀, bot⟩ := bot
  have : Nonempty Λ := ⟨U₀⟩
  obtain ⟨en, w841737⟩ := exists_surjective_nat Λ
  by_contra con
  choose W hW using fun n => not_forall.1 fun u => con ⟨en '' Iic n, (finite_Iic n).image en, u⟩
  have op := fun n => (Classical.not_imp.1 (hW n)).1
  choose S hS using fun n => s0.2 _ (op n).1
  suffices ∃ U, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∃ y, w496948 U y ∧ S n = w059429 (ws U y) by
    obtain ⟨U, h⟩ := this
    obtain ⟨k, rfl⟩ := w841737 U
    obtain ⟨n, ⟨y, u, v⟩, x⟩ := (h.and ((eventually_ge_atTop k).filter_mono Nat.hyperfilter_le_atTop)).exists
    exact hW n fun _ => ⟨_, ⟨k, x, rfl⟩, y, u, v ▸ hS n⟩
  generalize hyperfilter ℕ = 𝒰
  clear hW con
  obtain ⟨w, hw⟩ := w596902 𝒰 (fun n => w810138.F.dim 𝒳 (w357546 θ) (W n)) (finite_Iic _) fun n => w532452 _ _ (op n).2.1
  obtain ⟨m, hm⟩ := w596902 𝒰 (fun n => w810138.F.dim 𝒳 (w357546 θ) (S n)) (finite_Iic _) fun n => w532452 _ _ (w986635 (s0.1 _ (hS n).1.1).1)
  rcases w with _ | w
  · refine ⟨U₀, hw.mono fun n u => ?_⟩
    obtain ⟨y, hy⟩ := (op n).1.2.1
    obtain ⟨o, o'⟩ := bot y (w986635 (op n).1.1 hy)
    have e := w124154 (alg U₀ y o).1 (op n).1 (fun x x1 => by
      obtain ⟨w382937, r, -, e⟩ := o' x x1
      obtain ⟨T, t1, t2⟩ := (op n).1.1
      refine t2.superset ⟨w382937, fun f v => ?_⟩
      have z := (t2.subset hy).2 f v
      obtain ⟨k, P, p1, -, rfl⟩ := t1 v
      exact (congrArg (eval · P) e).trans ((hom p1 _ _).trans (mul_eq_zero_of_right _ z))) (u.le.trans (Nat.zero_le _))
    exact ⟨y, o, ((hS n).2 ⟨⟨U₀, y, o, rfl⟩, e.superset⟩).antisymm (e.subset.trans (hS n).1.2)⟩
  obtain ⟨Z₁, w617143, w020316⟩ := hN.wf {Z | w810138.F.v556251 𝒳 (w357546 θ) Z ∧ ∀ᶠ n in (𝒰 : Filter ℕ), W n ⊆ Z}
    ⟨V, hV.1, .of_forall fun n => (op n).2.1⟩ fun _ u => u.1
  obtain ⟨y₁, hy₁⟩ : Z₁.Nonempty := w617143.2.exists.elim fun n u => (op n).1.2.1.mono u
  obtain ⟨c₀, k, h, g1, g2, h0, 𝒪, w969539, w120277, w393090⟩ := w656176 y₁ (w986635 w617143.1 hy₁)
  have hh : ∀ᶠ n in (𝒰 : Filter ℕ), ¬ W n ⊆ {y ∈ 𝒳 | eval (θ y) h = 0} := Ultrafilter.eventually_not.2 fun u =>
    g2 (w020316 ⟨w674330 _ _ w617143.1 (w733844 g1), (w617143.2.and u).mono fun _ v => subset_inter v.1 v.2⟩ inter_subset_left hy₁).2.2
  choose 𝓡 w080042 using rel c₀
  have w955998 : ∀ {Z}, w810138.F.v556251 𝒳 (w357546 θ) Z → ∀ v ∈ Ω, pt v ∉ Z → ∀ᶠ v' in 𝓝 v, v' ∈ Ω ∧ pt v' ∉ Z :=
    fun ⟨T, t1, t2⟩ v u x => by
      obtain ⟨f, f1, f2⟩ : ∃ f ∈ T, f (pt v) ≠ 0 := by_contra fun n => x (t2.superset ⟨(mem v u), fun f y =>
        by_contra fun z => n ⟨f, y, z⟩⟩)
      obtain ⟨k, P, -, -, rfl⟩ := t1 f1
      exact Eventually.and (w813080.mem_nhds u) (((w007236 (γ := fun v => θ (pt v)) (fun i => w731638 i v u) P).continuousAt.eventually_ne
        f2).mono fun v' y z => y ((t2.subset z).2 _ f1))
  have w105420 : ∃ y ∈ V, θ y c₀ ≠ 0 := hh.exists.elim fun n u => (not_subset.1 u).elim fun y v =>
    ⟨y, (op n).2.1 v.1, h0 y (w986635 (op n).1.1 v.1) fun x => v.2 ⟨w986635 (op n).1.1 v.1, x⟩⟩
  replace w475049 := (w475049 _ _ _ _ _ w097175).2 c₀
  have w575652 : ∀ y ∈ 𝒳, θ y c₀ ≠ 0 → v343061 θ c₀ y ∈ zeroLocus ℂ (w255389 θ c₀ V) → y ∈ V := fun y u v x =>
    (w475049.1 V hV w105420).2.1.subset ⟨u, fun Q q k e => (mul_eq_zero.1 ((hom e _ _).symm.trans ((congrArg (eval · Q)
      (w489201 θ c₀ y).symm).trans (x Q q)))).resolve_left (pow_ne_zero _ (inv_ne_zero v))⟩
  have G : ∀ n, w810138.F.dim 𝒳 (w357546 θ) (W n) = w + 1 ∧ w810138.F.dim 𝒳 (w357546 θ) (S n) = m ∧
      ¬ W n ⊆ {y ∈ 𝒳 | eval (θ y) h = 0} → ∃ (l : Option (Fin m) × Option (Fin m) → Matrix N N ℂ) (j : Fin (w + 1) → κ)
      (s : (Fin (w + 1) → ℂ) → ι → ℂ) (η : _ → Fin m → ℂ) (R : _ → Matrix N N ℂ) (W' : Set A), w810138.F.v556251 𝒳 (w357546 θ) W' ∧
      (∃ O ∈ 𝒪, s 0 ∈ O) ∧ (∀ y ∈ V, y ∉ W' → ∀ z, w408743 (pl y) ε (w914363 l z) → y ∈ W n) ∧ (AnalyticAt ℂ s 0 ∧ AnalyticAt ℂ η 0 ∧ w964983 R 0) ∧
      ∀ᶠ τ in 𝓝 0, (s τ ∈ Ω ∧ pt (s τ) ∉ W') ∧ (pt (s τ) ∈ W n ∧ ((1 - pl (pt (s τ))) * w914363 l (η τ) = 0 ∧
        w914363 l (η τ) * R τ * pl (pt (s τ)) = pl (pt (s τ))) ∧ ε * w914363 l (η τ) = w914363 l (η τ) * ε) ∧
        ∀ i, v343061 θ c₀ (pt (s τ)) (j i) = v343061 θ c₀ (pt (s 0)) (j i) + τ i := fun n ⟨e1, e2, w694113⟩ => by
    obtain ⟨⟨U, y, o, w459056⟩, sub⟩ := (hS n).1
    obtain ⟨f1, f2⟩ := w399631 _ (w674330 _ _ hV.1 (s0.1 _ (hS n).1.1).1)
    obtain ⟨w207706, w816711⟩ := w514551 _ ((f1.diff (t := {W n})).insert {y ∈ 𝒳 | eval (θ y) h = 0}) (by
      rintro _ (rfl | u); exacts [w733844 g1, u.1.1.1.1])
    have w582664 := subset_sUnion_of_mem (mem_insert {y ∈ 𝒳 | eval (θ y) h = 0}
      ({Y | Maximal (fun Y => w810138.F.w989219 𝒳 (w357546 θ) Y ∧ Y ⊆ V ∩ S n) Y} \ {W n}))
    have sc := sec (W n) _ c₀ U y (op n).1 w207706 (fun u => by
      obtain ⟨Y, rfl | ⟨w223984, y2⟩, v⟩ := w816711 _ (op n).1 u
      · exact w694113 v
      have x := v.ssubset_of_ne (Ne.symm y2)
      have x1 := ((op n).2.2 Y w223984.1.1 x (w223984.1.2.trans inter_subset_left)).trans_le (dl (hS n).1.1 (w223984.1.2.trans inter_subset_right))
      have w838305 := (w760360 _ (op n).1).2 Y w223984.1.1 x
      rw [w309973 (hS n)] at x1
      omega) (fun x u v => h0 x u fun z => v (w582664 ⟨u, z⟩)) o (w459056 ▸ sub)
    rw [e1, ← (alg U y o).2, ← w459056, e2] at sc
    obtain ⟨l, j, s, η, R, c1, a1, a2, a3, w560602⟩ := sc
    refine ⟨l, j, s, η, R, _, w207706, w120277 _ a2 fun z => a3 (w582664 ⟨mem _ a2, z⟩), fun x u v z q => ?_, a1,
      (a1.1.continuousAt.eventually (w955998 w207706 _ a2 a3)).and w560602⟩
    obtain ⟨Y, w223984, y2⟩ := f2.subset ⟨u, c1 x (w986635 hV.1 u) z q⟩
    exact by_contra fun nn => v ⟨Y, Or.inr ⟨w223984, fun e => nn (e.subset y2)⟩, y2⟩
  have : Nonempty κ := ⟨c₀⟩
  choose! l j s₀ η R W' w979360 G2 w792351 w172155 w557516 using G
  obtain ⟨O, hO, P⟩ := (Ultrafilter.eventually_exists_mem_iff w969539).1 ((hw.and (hm.and hh)).mono fun n u =>
    (G2 n u).imp fun O v => And.intro v.1 (And.intro u v.2))
  obtain ⟨w002667, w968591, σ, _, e, x₀, H, w946805, a, B, w817409, w029795⟩ := w393090 O hO
  let φ := fun (l : Option (Fin m) × Option (Fin m) → Matrix N N ℂ) (v : ι → ℂ) => w353116 (x₀ v) (H v) l
  obtain ⟨a', F⟩ : ∃ a', w502732 O φ w946805 a' := w799364 _ w968591 w817409 fun v u => (w029795 v u).2
  replace F := F.ext (ρ := Fin m ⊕ N × N)
  have w379932 : ∀ l (v : ι ⊕ Fin m ⊕ N × N → ℂ), v ∘ Sum.inl ∈ O → Sum.elim (φ l (v ∘ Sum.inl)) (v ∘ Sum.inr) ∘ Sum.inl ∘ Sum.inl ∘ e =
    v343061 θ c₀ (pt (v ∘ Sum.inl)) := fun l v u => (w029795 _ u).1.1
  have zc : ∀ l (v : ι ⊕ Fin m ⊕ N × N → ℂ), v ∘ Sum.inl ∈ O → Sum.elim (φ l (v ∘ Sum.inl)) (v ∘ Sum.inr) ∈ w091238 e m (w255389 θ c₀ V) π ε →
      pt (v ∘ Sum.inl) ∈ V ∧ w408743 (pl (pt (v ∘ Sum.inl))) ε (w914363 l fun i => v (.inr (.inl i))) := fun l v u z => by
    obtain ⟨⟨x0, w838305, w862646, w023185⟩, -, x1, -⟩ := w029795 _ u
    refine (w016158.1 z).imp (fun z => w575652 _ (mem _ (w002667 _ u).1) (w002667 _ u).2 ((congrArg (· ∈ _) x0).mp z))
      (And.imp (w382937 x1 w838305 w862646 _ _).1 fun z => ((isUnit_iff_isUnit_det _).2 x1.isUnit).mul_left_cancel ?_)
    rwa [← mul_assoc ε, w023185, mul_assoc, mul_assoc] at z
  let s := fun n τ => Sum.elim (s₀ n τ) (Sum.elim (η n τ) fun p : N × N => (R n τ * (H (s₀ n τ))⁻¹ * π) p.1 p.2)
  have w167404 := fun n u (v : s₀ n 0 ∈ O) => (w557516 n u).and ((w172155 n u).1.continuousAt.eventually (w968591.mem_nhds v))
  obtain ⟨j₀, hj⟩ := w596902 𝒰 j finite_univ fun _ => trivial
  obtain ⟨A, hA⟩ := w466859 (w255389 θ c₀ V : Set (MvPolynomial κ ℂ))
  obtain ⟨l₀, β, t₀, w277002, w747348, w583709, w462446, b, w810668, w623347⟩ := w314632 w999659 F (Sum.inl ∘ Sum.inl ∘ e) j₀ 𝒰 l s (w678892 e m (w255389 θ c₀ V) π ε)
    ((countable_iUnion fun U => (𝓡 U).countable_toSet).union (A.countable_toSet.image (rename Sum.inr)))
    ((P.and hj).mono fun n u => ⟨analyticAt_pi_iff.2 (by
      obtain ⟨a1, a2, a3⟩ := w172155 n u.1.1
      have x := (w029795 _ u.1.2).2.2
      rintro (i | i | p)
      exacts [analyticAt_pi_iff.1 a1 i, analyticAt_pi_iff.1 a2 i,
        (w964983.mul a3 fun p q => (w964983.v308409 x.2.1 x.1 p q).comp a1).mul (w964983.const _) p.1 p.2]), u.1.2, (w167404 n u.1.1 u.1.2).mono fun τ v => by
      obtain ⟨⟨x0, w838305, w862646, w023185⟩, -, x1, -⟩ := w029795 _ v.2
      refine ⟨w016158.2 ⟨fun f y => y _ ⟨_, ⟨(op n).2.1 v.1.2.1.1, (w002667 _ v.2).2⟩, x0.symm⟩, (w382937 x1 w838305 w862646 _ _).2 v.1.2.1.2.1, ?_⟩, fun i =>
        (congrFun x0 _).trans ((u.2 ▸ v.1.2.2 i).trans (congrArg (· + τ i) (congrFun (w029795 _ u.1.2).1.1 _).symm))⟩
      exact (mul_assoc _ _ _).symm.trans ((congrArg (· * _) w023185).trans ((mul_assoc _ _ _).trans
        ((congrArg _ v.1.2.1.2.2).trans (mul_assoc _ _ _).symm)))⟩)
  have hβ : w810138.w750543 β := differentiableOn_pi.1 w747348.differentiableOn
  have z0 := Metric.mem_ball_self (x := (0 : ℂ)) one_pos
  have w010263 := fun t u => w002667 _ (w462446 t u).1
  rw [w379932 _ _ (w462446 0 z0).1, w379932 _ _ (w462446 t₀ w277002).1] at w583709 w623347
  have w837989 : ∀ p : N × N, ∃ f : MvPolynomial (Fin m) ℂ, ∀ z, eval z f = w914363 l₀ z p.1 p.2 := fun p =>
    ⟨∑ a : Option (Fin m) × Option (Fin m), a.1.elim 1 X * a.2.elim 1 X * C (l₀ a p.1 p.2), fun z => by
      simp only [w914363, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, eval_C]
      exact Finset.sum_congr rfl fun ⟨a, a'⟩ _ => by cases a <;> cases a' <;> simp⟩
  have hq : w810138.w750543 (w810138.w536605 fun t => w914363 l₀ fun i => β t (.inr (.inl i))) := fun p => (w837989 p).elim fun f e =>
    DifferentiableOn.congr (fun t u => (w007236 (γ := fun t i => β t (.inr (.inl i)))
      (fun i => analyticAt_pi_iff.1 (w747348 t u) _) f).differentiableAt.differentiableWithinAt) fun t _ => (e _).symm
  obtain ⟨U, o, u1, w780697⟩ := as c₀ (fun t => β t ∘ Sum.inl) _ _ (fun i => hβ _) hq
    ((t1 _ _ _ (fun t i => β t (.inr (.inl i))) _ (fun i => hβ _) hq (w072893 _)).2 fun p => (w837989 p).elim fun f e =>
      ⟨Polynomial.X - Polynomial.C f, ⟨0, z0, ((Polynomial.monic_X_sub_C f).map _).ne_zero⟩, fun t _ => by simp [e, w810138.w536605]⟩)
    (fun t u => ⟨w010263 t u, (zc l₀ _ (w462446 t u).1 (w462446 t u).2).2⟩) ⟨t₀, w277002, fun e => w583709 (congrArg (v343061 θ c₀) e)⟩
  have w011199 := w780697 b fun i => (w810668 i).imp fun f x => ⟨x.1, fun t u => by simpa only [w379932 _ _ (w462446 t u).1] using x.2 t u⟩
  rw [Fintype.card_fin] at w011199
  refine ⟨U, (P.and w623347).mono fun n u => ?_⟩
  obtain ⟨τ, ⟨Y, w223984, y2, w501625⟩, v, w370381⟩ := (u.2.and_eventually (w167404 n u.1.1 u.1.2)).exists
  rw [w379932 _ (s n τ) w370381] at y2
  replace u := u.1
  have w043532 : pt (s n τ ∘ Sum.inl) ∈ 𝒳 := mem _ v.1.1
  have p0 : θ (pt (s n τ ∘ Sum.inl)) c₀ ≠ 0 := (w002667 _ w370381).2
  have w564119 : ∀ q ∈ Y, q ∈ zeroLocus ℂ (w255389 θ c₀ V) := fun q x => (hA q).1 fun f y => (w300128 _ q f).symm.trans
    ((y2 q x).1 _ (Or.inr ⟨f, y, rfl⟩) ((w300128 _ _ f).trans ((hA _).2 (w379932 _ _ (w462446 t₀ w277002).1 ▸ (w462446 t₀ w277002).2.1 :) f y)))
  have w492572 : ∃ y ∈ W n, θ y c₀ ≠ 0 := (not_subset.1 u.1.2.2).imp fun y v =>
    ⟨v.1, h0 y (w986635 (op n).1.1 v.1) fun x => v.2 ⟨w986635 (op n).1.1 v.1, x⟩⟩
  have w488934 : vanishingIdeal ℂ Y ≤ w255389 θ c₀ (W n) := by_contra fun nn => by
    obtain ⟨g, w586492, w656176⟩ := w513583 w456038 (w475049.1 _ (op n).1 w492572).1 (left_lt_sup.2 nn) ((w595371 _ c₀ (op n).1 w492572).symm.trans u.1.1).le j₀
    refine w586492 (w501625 _ ((continuous_pi fun i => continuous_apply (Sum.inl i)).continuousAt.eventually
      ((w955998 (w979360 n u.1) _ v.1.1 v.1.2).and (w968591.mem_nhds w370381))) g fun x w802905 w538570 w179563 => (congrArg (fun y => eval (y ∘ j₀) g) (w379932 _ x w802905.2)).trans
        ((eval_rename j₀ (v343061 θ c₀ (pt (x ∘ Sum.inl))) g).symm.trans ?_))
    have z := zc _ x w802905.2 w538570
    exact (show w255389 θ c₀ (W n) ⊔ vanishingIdeal ℂ Y ≤ RingHom.ker (eval (v343061 θ c₀ (pt (x ∘ Sum.inl)))) from sup_le
      (fun f y => y _ ⟨_, ⟨w792351 n u.1 _ z.1 w802905.1.2 _ z.2, (w002667 _ w802905.2).2⟩, rfl⟩) fun f y => y _ (w379932 _ x w802905.2 ▸ w179563)) w656176
  generalize pt (s n τ ∘ Sum.inl) = p at w043532 p0 y2
  let 𝒞 := ⋃ y ∈ {y | w496948 U y ∧ p ∈ w059429 {y}},
    {Y | Maximal (fun Y => w810138.F.w989219 𝒳 (w357546 θ) Y ∧ Y ⊆ V ∩ w059429 (ws U y)) Y}
  have w591178 : 𝒞.Countable := Countable.biUnion (w361913 U p)
    fun y x => (w399631 _ (w674330 _ _ hV.1 (alg U y x.1).1.1)).1.countable
  have w321856 : ∀ E, w810138.F.w989219 𝒳 (w357546 θ) E → (∃ y ∈ E, θ y c₀ ≠ 0) → ∀ 𝒟 ⊆ 𝒞, (∀ y ∈ E, θ y c₀ ≠ 0 → y ∈ ⋃₀ 𝒟) →
      ∃ C ∈ 𝒟, E ⊆ C := fun E e1 ⟨y, e2, w694113⟩ 𝒟 w033666 w574061 => by
    obtain ⟨C, rfl | x, x'⟩ := w511153 E _ e1 ((w591178.mono w033666).insert {y ∈ 𝒳 | eval (θ y) (X c₀) = 0}) (by
      rintro _ (rfl | x)
      exacts [w733844 (isHomogeneous_X ℂ c₀), (mem_iUnion₂.1 (w033666 x)).elim fun _ z => z.2.1.1.1]) fun y x => by
        rw [sUnion_insert]
        exact or_iff_not_imp_left.2 fun z => w574061 y x fun z' => z ⟨w986635 e1.1 x, (eval_X _).trans z'⟩
    exacts [absurd ((eval_X _).symm.trans (x' e2).2) w694113, ⟨C, x, x'⟩]
  obtain ⟨C, ⟨c1, c2⟩, w915672⟩ := w321856 _ (op n).1 w492572 {C ∈ 𝒞 | b + w ≤ w810138.F.dim 𝒳 (w357546 θ) C} (sep_subset _ _) fun x x1 w838305 => by
    have w295574 := w986635 (op n).1.1 x1
    obtain ⟨Q, w087246, w105579, w358612, w862949⟩ := (y2 (v343061 θ c₀ x) (w223984.subset fun f y => w488934 y _ ⟨x, ⟨x1, w838305⟩, rfl⟩)).2
    obtain ⟨e1, e2⟩ := (w475049.2 Q ((show w255389 θ c₀ 𝒳 ≤ w255389 θ c₀ V from vanishingIdeal_anti_mono (image_mono fun _ z =>
      ⟨w986635 hV.1 z.1, z.2⟩)).trans (le_trans (b := vanishingIdeal ℂ (zeroLocus ℂ Q)) (fun f y z z' => w564119 z (w862949 z') f y) (IsPrime.vanishingIdeal_zeroLocus (K := ℂ) Q).le))).2 w087246
      ((w097175.w344779 x w295574).imp fun T t => ⟨t.1, fun y => t.2 (by
        simpa [v343061, Finset.prod_eq_zero_iff, w838305] using w358612 _ y)⟩)
    have w274113 : x ∈ v246913 𝒳 θ Q := ⟨w295574, fun f y k e => (mul_eq_zero.1 ((hom e _ _).symm.trans ((congrArg (eval · f)
      (w489201 θ c₀ x).symm).trans (w358612 f y)))).resolve_left (pow_ne_zero _ (inv_ne_zero w838305))⟩
    obtain ⟨C, c1, c2⟩ := w321856 _ e1 ⟨x, w274113, w838305⟩ 𝒞 subset_rfl fun q w617143 w020316 => by
      have w117776 := w862949 (a := v343061 θ c₀ q) fun f y => e2.ge y _ ⟨q, ⟨w617143, w020316⟩, rfl⟩
      obtain ⟨y, w802905, w538570, w179563⟩ := (w080042 U p w043532 q w617143.1 p0 w020316).1 fun f y => (y2 _ w117776).1 f (Or.inl (mem_iUnion.2 ⟨U, y⟩))
        ((w080042 U _ (mem _ (w010263 0 z0).1) _ (mem _ (w010263 t₀ w277002).1) (w010263 0 z0).2 (w010263 t₀ w277002).2).2 ⟨_, o, w415444 _ rfl, w415444 _ (u1 t₀ w277002)⟩ f y)
      obtain ⟨C, c1, c2⟩ := (w399631 _ (w674330 _ _ hV.1 (alg U y w802905).1.1)).2.subset ⟨w575652 q w617143.1 w020316 (w564119 _ w117776), w179563⟩
      exact ⟨C, mem_iUnion₂.2 ⟨y, ⟨w802905, w538570⟩, c1⟩, c2⟩
    exact ⟨C, ⟨c1, (w105579.trans ((w595371 _ c₀ e1 ⟨x, w274113, w838305⟩).trans (congrArg _ e2)).ge).trans (w532452 _ _ c2)⟩, c2 w274113⟩
  obtain ⟨y, ⟨w802905, -⟩, w905775⟩ := mem_iUnion₂.1 c1
  have d1 := dl ⟨U, y, w802905, rfl⟩ (w905775.1.2.trans inter_subset_right)
  have d2 := (alg U y w802905).2
  have d3 := u.1.1
  have w485701 := u.1.2.1
  obtain rfl : W n = C := by_contra fun nn => by
    have := (op n).2.2 C w905775.1.1 (w915672.ssubset_of_ne nn) (w905775.1.2.trans inter_subset_left)
    rw [w309973 (hS n)] at this
    omega
  exact ⟨y, w802905, w124154 (s0.1 _ (hS n).1.1) (alg U y w802905).1 ((hS n).2 ⟨⟨U, y, w802905, rfl⟩, w905775.1.2.trans inter_subset_right⟩) (by omega)⟩

end w175273.G
