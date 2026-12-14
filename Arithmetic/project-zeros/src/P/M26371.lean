module

public import P.M70258
public import P.M17583
public import P.M23301
public import P.M70864
public import P.M44414
public import P.M03106
public import P.M30268

@[expose] public section

open scoped NNReal

noncomputable section

namespace w920300.w502244.w712366

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244

theorem w261869 {A : v746865} (x : A.M.F) : (0 : A.M.F) ⊞₂ x = x := by
  have h := w224828 (0 : ℝ≥0) 1 x
  rwa [w903466.zero_smul', one_smul, zero_add, one_smul] at h

theorem w765001 {A : v746865} {ι : Type} (s : Finset ι) (u u' : ι → A.M.F) :
    dist (w381257 s u) (w381257 s u') ≤ ∑ i ∈ s, dist (u i) (u' i) := by
  unfold w381257
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (w933315 _ _ _ _).trans (add_le_add le_rfl ih)

variable {σ Pl w776805 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] (e : w561867 Pl w776805 σ)

def v118388 (β : σ) : σ :=
  match e.symm β with
  | Sum.inl (π, _) => e.up π
  | Sum.inr _ => β

def w190168 {q : σ → ℕ} (v : ℤ) (X : Box q) (α : σ) : Fin 2 :=
  match e.symm α with
  | Sum.inl (π, i) => if i = 0 then e.w602819 v X π else 0
  | Sum.inr _ => 0

def w631961 (q : σ → ℕ) (α : σ) (c : Fin 2) : ℤ :=
  match e.symm α with
  | Sum.inl (_, i) => if i = 0 then (q α : ℤ) * (c : ℕ) else 0
  | Sum.inr _ => 0

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] in
theorem w728431 {q : σ → ℕ} [∀ α, NeZero (q α)] {v : ℤ} (w573381 : 0 ≤ v)
    (w008990 : ∀ π, v * q (e.lo π) ≤ q (e.up π)) (X : Box q) (α : σ) :
    w460469 e v X α = w631961 e q α (w190168 e v X α) := by
  obtain ⟨x, rfl⟩ := e.surjective α
  rcases x with ⟨π, i⟩ | j
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · simp only [w460469, w631961, w190168, Equiv.symm_apply_apply, ite_true, w561867.w602819]
      rcases w267862 e w573381 w008990 X π  with h | h <;> simp [h]
    · simp [w460469, w631961]
  · simp [w460469, w631961]

def w609213 (Q₀ q : σ → ℕ) :
    Box Q₀ × Box q ≃ ∀ α, ZMod (Q₀ α) × ∀ b : {β // v118388 e β = α}, ZMod (q b.1) where
  toFun p α := (p.1 α, fun b => p.2 b.1)
  invFun r := (fun α => (r α).1, fun β => (r (v118388 e β)).2 ⟨β, rfl⟩)
  left_inv _ := rfl
  right_inv r := by
    funext α
    refine Prod.ext rfl (funext fun b => ?_)
    obtain ⟨β, rfl⟩ := b
    rfl

theorem w143617 {w : w883580.w178017} {sc : w816080} {q Q₀ : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q₀ α)]
    {v : ℤ} (w573381 : 0 ≤ v) (w008990 : ∀ π, v * q (e.lo π) ≤ q (e.up π)) (w686030 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α)
    {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.w514595 sc (Q₀ α) (st α)) :
    Le (fun b X => w959809 e v b X) (w889322.v361912 fun α => (J α).tow223076.tow889322) (w062687 1 (e.w602819 v) (v665726 : w889322 w (Box q)))
      (Fintype.card σ * (50 * sc.e + 20 * w176568 (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T)) := by
  refine ⟨fun d => (Equiv.addRight (fun α => ((w460469 e v d α : ℤ) : ZMod (Q₀ α)))).bijective, fun A X w611673 => ?_⟩
  set B : ∀ α, w131897 → ZMod (Q₀ α) := fun α o => A o α with w332491
  set W : ∀ α, w131897 → Fin 2 := fun α o => w190168 e v (X o) α with w591657
  set E : ∀ α, w131897 → ZMod (Q₀ α) × ∀ b : {β // v118388 e β = α}, ZMod (q b.1) :=
    fun α o => (A o α, fun b => X o b.1) with w730890
  have hR : w369767 fun o α => E α o := w063112.w523873 w611673 (w609213 e Q₀ q)
  obtain ⟨w286941, hRI⟩ := w834876.mp hR
  have hBX : ∀ α, w369767 (B α) ∧ Indep (B α) (fun o => (E α o).2) := fun α =>
    let h := w250976.mp (w286941 α); ⟨h.1, h.2.2⟩
  have w716797 : ∀ α, w704569 (W α) (fun o => (E α o).2) := by
    intro α ω ω' h
    obtain ⟨x, rfl⟩ := e.surjective α
    rcases x with ⟨π, i⟩ | j
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      · have hu : v118388 e (e.up π) = e (Sum.inl (π, 0)) := by simp [v118388, w561867.up]
        have hl : v118388 e (e.lo π) = e (Sum.inl (π, 0)) := by simp [v118388, w561867.lo, w561867.up]
        have h1 : X ω (e.up π) = X ω' (e.up π) := congrFun h ⟨e.up π, hu⟩
        have h2 : X ω (e.lo π) = X ω' (e.lo π) := congrFun h ⟨e.lo π, hl⟩
        simp only [w591657, w190168, Equiv.symm_apply_apply, ite_true, w561867.w602819, w561867.v046045, h1, h2]
        rfl
      · simp [w591657, w190168]
    · simp [w591657, w190168]
  have w739831 : ∀ α, Indep (B α) (W α) := fun α => (hBX α).2.mono (fun _ _ h => h) (w716797 α)
  have w791558 : ∀ α, Loc (W α) := fun α => (w739831 α).2.1
  have w903072 : w380137 fun α => v908891 (B α) (W α) := w380137.w318014 hRI fun α ω ω' h => by
    have h1 : B α ω = B α ω' := congrArg Prod.fst h
    have h2 : W α ω = W α ω' := w716797 α ω ω' (congrArg Prod.snd h)
    simp only [v908891, h1, h2]
  have w694585 : w380137 W := w380137.w318014 hRI fun α ω ω' h => w716797 α ω ω' (congrArg Prod.snd h)
  have w955620 : ∀ α, w369767 (B α) := fun α => (hBX α).1
  have w203289 : w851296 w.A.tow058570 (fun o => e.w602819 v (X o)) = w851296 w.A.tow058570 (fun o α => W α o) := by
    refine w572385.w148087 (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · funext π
      have h3 := congrFun h (e.up π)
      simpa [w591657, w190168, w561867.up] using h3
    · funext α
      simp only [w591657, w190168]
      rw [h]
  have w392273 : w851296 w.A.tow058570 (fun o α => W α o) = w381257 Finset.univ fun α => w851296 w.A.tow058570 (W α) :=
    (w950493 w.A w694585 w791558).symm
  have w800729 : ∀ α, (fun o => w959809 e v (A o) (X o) α) = v156606 (B α) (fun o => w631961 e q α (W α o)) := by
    intro α
    funext o
    simp only [w959809, v156606, w332491, w591657, w728431 e w573381 w008990]
  have w213914 : ∀ α, w369767 (v156606 (B α) (fun o => w631961 e q α (W α o))) := fun α =>
    (Indep.w381272 (w955620 α) (w739831 α) fun c => Equiv.addRight ((w631961 e q α c : ℤ) : ZMod (Q₀ α))).1
  have hx0 : ∀ α, ((J α).Y (B α)).v463997 = 0 ∧ v050344 (v908891 (B α) (W α)) ((J α).Y (B α)) := fun α =>
    ⟨(J α).tow223076.mean _ (w955620 α), ((J α).tow223076.fix _ (w955620 α)).mono fun ω ω' h => congrArg Prod.fst h⟩
  have hx1 : ∀ α, ((J α).Y (v156606 (B α) (fun o => w631961 e q α (W α o)))).v463997 = 0 ∧
      v050344 (v908891 (B α) (W α)) ((J α).Y (v156606 (B α) (fun o => w631961 e q α (W α o)))) := fun α =>
    ⟨(J α).tow223076.mean _ (w213914 α), ((J α).tow223076.fix _ (w213914 α)).mono fun ω ω' h => by
      have h1 : B α ω = B α ω' := congrArg Prod.fst h
      have h2 : W α ω = W α ω' := congrArg Prod.snd h
      simp only [v156606, h1, h2]⟩
  have hy : ∀ α, (w851296 w.A.tow058570 (W α)).v463997 = 0 ∧ v050344 (v908891 (B α) (W α)) (w851296 w.A.tow058570 (W α)) :=
    fun α => ⟨w538099 _ (w791558 α), (w866599 (w791558 α)).mono fun ω ω' h => congrArg Prod.snd h⟩
  have w575353 := (w154686 w903072 hx0 hy).1
  have r1 := (w154686 w903072 hx1 hy).1
  have hH : ∀ α, H (W α) ≤ sc.G := fun α => by
    have h1 := w340130 (w791558 α)
    norm_num at h1
    linarith [sc.w487912, sc.w935568, Real.log_two_lt_d9]
  have w216720 : (4 : ℝ) ≤ sc.T ^ 10 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) sc.w487912 10)
  have w242663 : (sc.T ^ 10)⁻¹ ≤ 1 / 4 := by
    have h1 := inv_anti₀ (by norm_num : (0 : ℝ) < 4) w216720
    simpa [one_div] using h1
  have hκ : ∀ α c, |(w631961 e q α c : ℝ)| ≤ (sc.T ^ 10)⁻¹ * Q₀ α := by
    intro α c
    have hq : (q α : ℝ) ≤ (sc.T ^ 10)⁻¹ * Q₀ α := by
      rw [le_inv_mul_iff₀ (by positivity)]
      linarith [w686030 α]
    have h0 : (0 : ℝ) ≤ (sc.T ^ 10)⁻¹ * Q₀ α := by positivity
    obtain ⟨x, rfl⟩ := e.surjective α
    rcases x with ⟨π, i⟩ | j
    · by_cases hi : i = 0
      · subst hi
        fin_cases c <;> simp [w631961] <;> linarith
      · simpa [w631961, hi] using h0
    · simpa [w631961] using h0
  have hgoal : dist (w381257 Finset.univ (fun α => (J α).Y (B α)) ⊞₂ w851296 w.A.tow058570 (fun o α => W α o))
      (w381257 Finset.univ (fun α => (J α).Y (v156606 (B α) (fun o => w631961 e q α (W α o)))) ⊞₂
        w851296 w.A.tow058570 (fun o α => W α o)) ≤
      Fintype.card σ * (50 * sc.e + 20 * w176568 (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T) := by
    rw [w392273, w575353, r1]
    refine (w765001 _ _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => 50 * sc.e + 20 * w176568 (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T)
      fun α _ => ?_).trans (le_of_eq ?_)
    · rw [dist_comm]
      exact w178017.w514595.w703757 w (J α) (w955620 α) (w791558 α) (w739831 α) (hH α) (w631961 e q α) w242663 (hκ α)
    · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have w990265 : (fun α => (J α).tow223076.Y (fun o => w959809 e v (A o) (X o) α)) =
      fun α => (J α).Y (v156606 (B α) (fun o => w631961 e q α (W α o))) := funext fun α => by rw [w800729 α]
  change dist (w381257 Finset.univ (fun α => (J α).tow223076.Y (fun o => A o α)) ⊞₂
      ((0 : w.A.M.F) ⊞₂ (1 : ℝ≥0) • w851296 w.A.tow058570 fun o => e.w602819 v (X o)))
      (w381257 Finset.univ (fun α => (J α).tow223076.Y (fun o => w959809 e v (A o) (X o) α)) ⊞₂
      ((0 : w.A.M.F) ⊞₂ (1 : ℝ≥0) • w851296 w.A.tow058570 fun o => e.w602819 v (X o))) ≤ _
  rw [one_smul, w261869, w203289, w990265]
  exact hgoal

end w920300.w502244.w712366
