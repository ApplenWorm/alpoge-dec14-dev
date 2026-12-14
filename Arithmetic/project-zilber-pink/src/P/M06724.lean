module
public import P.M47972
public import P.M63690
public import P.M30227
public import P.M03106
public import P.M20407
public import P.M44202
public import P.M34394
public import P.M49789
public import P.M65340

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w883580.w101841
open w357961 w357961.w080701 w357961.w903466 w883580

theorem w934199 (w : w178017) (P : Nat.Primes) (a b : w.A.M.F) :
    w530770 a b ≤ w530770 (w.A.w420401 P a) (w.A.w420401 P b) := by
  have h1 := v758105 a b
  have h2 := v758105 (w.A.w420401 P a) (w.A.w420401 P b)
  rw [v746865.w466093, v746865.w466093] at h2
  have h3 := w.w429674 P a b
  have h4 := dist_nonneg (x := w.A.w420401 P a) (y := w.A.w420401 P b)
  nlinarith

theorem w691970 (w : w178017) (P : Nat.Primes) {Γ : Type} {Z : w131897 → Γ} (h : Loc Z) :
    w.A.w420401 P (w851296 w.A.tow058570 Z) = w851296 (w.A.res P) Z :=
  w.A.w576876 P (w437213 h)

theorem w050121 {Y : Type} [MulAction (↥w328301) Y] [MetricSpace Y] [w903466 Y] [v767560 Y]
    [IsIsometricSMul (↥w328301) Y] [SMulCommClass (↥w328301) ℝ≥0 Y] {Γ : Type} {Z : w131897 → Γ} {x y : Y}
    (hx : w080701.v050344 Z x) (hy : w080701.v050344 Z y) : w080701.v050344 Z (x ⊞₂ y) := by
  intro g hg
  rw [w497732, hx g hg, hy g hg]

theorem w174452 {Y : Type} [MulAction (↥w328301) Y] [MetricSpace Y] [w903466 Y] [v767560 Y]
    [IsIsometricSMul (↥w328301) Y] [SMulCommClass (↥w328301) ℝ≥0 Y] {Γ : Type} {Z : w131897 → Γ} {x : Y}
    (hx : w080701.v050344 Z x) (c : ℝ≥0) : w080701.v050344 Z (c • x) := by
  intro g hg
  rw [smul_comm g c x, hx g hg]

theorem w455801 {Γ : Type} (g : ↥w328301) (Z : w131897 → Γ) : w205776 g⁻¹ (w205776 g Z) = Z := by
  funext ω
  simp [w205776, Equiv.Perm.inv_def]

theorem w959869 {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, w131897 → Γ j} (h : w380137 Z)
    {a b : ι} (hab : a ≠ b) : Indep (Z a) (Z b) := by
  obtain ⟨g, I, hd, hI⟩ := h.w731748
  have h1 := (w188743 (hI a) (hI b) (hd hab)).w205776 g⁻¹
  rwa [w455801, w455801] at h1

theorem w926607 {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    {X : ∀ α, w131897 → ZMod (q α)} {P n : ℕ} [NeZero P] {w654877 : w131897 → Fin n → σ → ZMod P}
    (w300802 : w369767 (v908891 (fun ω α => X α ω) w654877)) (α : σ) :
    w369767 (X α) ∧ w369767 (w541049 w654877 α) ∧ Indep (X α) (w541049 w654877 α) := by
  obtain ⟨hX, hW, hi⟩ := w250976.mp w300802
  have w292249 : w369767 fun ω β => w541049 w654877 β ω :=
    w063112.w523873 hW (Equiv.piComm fun (_ : Fin n) (_ : σ) => ZMod P)
  refine ⟨(w834876.mp hX).1 α, (w834876.mp w292249).1 α, hi.mono (fun ω ω' h => congrFun h α) ?_⟩
  intro ω ω' h
  funext k
  simp only [w541049, h]

theorem w805150 {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    {X : ∀ α, w131897 → ZMod (q α)} {P n : ℕ} [NeZero P] {w654877 : w131897 → Fin n → σ → ZMod P}
    (w300802 : w369767 (v908891 (fun ω α => X α ω) w654877)) (α : σ) :
    w369767 (fun ω k => w398963 P (w136914 (X α)) ω + w541049 w654877 α ω k) ∧
      Indep (X α) (fun ω k => w398963 P (w136914 (X α)) ω + w541049 w654877 α ω k) := by
  obtain ⟨_, w752705, hi⟩ := w926607 w300802 α
  have h := Indep.w381272 w752705 hi.symm fun x => Equiv.addLeft (fun _ : Fin n => (((x.val : ℕ) : ℤ) : ZMod P))
  exact ⟨h.1, h.2.symm⟩

variable (w : w178017) {σ : Type} [Fintype σ] [DecidableEq σ] {q Ω v : σ → ℕ} [∀ α, NeZero (q α)]
  [∀ α, NeZero (v α)]

omit [∀ α, NeZero (v α)] in
theorem w334479 (S : ∀ α, (w131897 → ZMod (q α)) → w.A.M.F) (hS : ∀ α, Eqv (S α)) {X : ∀ α, w131897 → ZMod (q α)}
    {P n : ℕ} [NeZero P] {w654877 : w131897 → Fin n → σ → ZMod P} (w300802 : w369767 (v908891 (fun ω α => X α ω) w654877)) (β : σ) :
    w080701.v050344 (v908891 (X β) (w541049 w654877 β)) (w788184 w Ω v S X w654877 β) := by
  obtain ⟨w755456, w703229, _⟩ := w926607 w300802 β
  have hB1 : w704569 (X β) (v908891 (X β) (w541049 w654877 β)) := fun ω ω' h => congrArg Prod.fst h
  have w347809 : w704569 (w541049 w654877 β) (v908891 (X β) (w541049 w654877 β)) := fun ω ω' h => congrArg Prod.snd h
  have w789047 : w704569 (w659160 (Ω β) (v β) (X β)) (v908891 (X β) (w541049 w654877 β)) := fun ω ω' h => by
    have h1 : X β ω = X β ω' := congrArg Prod.fst h
    simp only [w659160, h1]
  refine w050121 (w050121 (((hS β).v062926 w755456).mono hB1) (w174452 ((w866599 ?_).mono w789047) _))
    ((w866599 w703229.1).mono w347809)
  exact w755456.1.w966344 fun ω ω' h => by simp only [w659160, h]

omit [∀ α, NeZero (v α)] in
theorem w711509 (S : ∀ α, (w131897 → ZMod (q α)) → w.A.M.F) (hS : ∀ α, Eqv (S α))
    {X : ∀ α, w131897 → ZMod (q α)} {P n : ℕ} [NeZero P] {w654877 : w131897 → Fin n → σ → ZMod P}
    (w300802 : w369767 (v908891 (fun ω α => X α ω) w654877)) (α : σ) {Γ : Type} {Z : w131897 → Γ}
    (w512847 : w704569 Z (v908891 (X α) (w541049 w654877 α))) :
    w530770 (w851296 w.A.tow058570 Z) (w788184 w Ω v S X w654877 α) ≤
      w530770 (w381257 Finset.univ (w788184 w Ω v S X w654877)) (w851296 w.A.tow058570 Z) := by
  rw [w044525 (w381257 Finset.univ _)]
  refine le_trans (le_of_eq ?_) (w667358 _ _ _)
  rw [Finset.sum_eq_single α]
  · intro β _ hβ
    have hind : Indep (v908891 (X β) (w541049 w654877 β)) Z :=
      (w959869 (w287373 w300802) hβ).mono (fun _ _ h => h) w512847
    rw [w044525]
    exact (w075432 hind (w334479 w S hS w300802 β)).2
  · intro h
    exact absurd (Finset.mem_univ α) h

omit [∀ α, NeZero (v α)] in
theorem w910812 (S : ∀ α, (w131897 → ZMod (q α)) → w.A.M.F) (hS : ∀ α, Eqv (S α)) {X : ∀ α, w131897 → ZMod (q α)}
    {P n : ℕ} [NeZero P] {w654877 : w131897 → Fin n → σ → ZMod P} (w300802 : w369767 (v908891 (fun ω α => X α ω) w654877)) (α : σ) :
    ((n : ℝ) - 2) * Real.log P ≤
      w530770 (w851296 w.A.tow058570 fun ω k => w398963 P (w136914 (X α)) ω + w541049 w654877 α ω k) (w788184 w Ω v S X w654877 α) := by
  obtain ⟨w093696, w752705, w047622⟩ := w926607 w300802 α
  obtain ⟨_, hTi⟩ := w805150 w300802 α
  have w693917 : w704569 (w659160 (Ω α) (v α) (X α)) (X α) := fun ω ω' h => by simp only [w659160, h]
  have w669738 : w704569 (w398963 P (w136914 (X α))) (X α) := fun ω ω' h => by simp only [w398963, w136914, h]
  have h1 : w530770 (w851296 w.A.tow058570 fun ω k => w398963 P (w136914 (X α)) ω + w541049 w654877 α ω k) (S α (X α)) = 0 := by
    rw [w044525]
    exact (w075432 hTi ((hS α).v062926 w093696)).2
  have h2 : w530770 (w851296 w.A.tow058570 fun ω k => w398963 P (w136914 (X α)) ω + w541049 w654877 α ω k)
      ((n : ℝ≥0) • w851296 w.A.tow058570 (w659160 (Ω α) (v α) (X α))) = 0 := by
    rw [w659468, (w878789 (hTi.symm.mono (fun _ _ h => h) w693917)).2, mul_zero]
  have h3 : ((n : ℝ) - 2) * Real.log P ≤ w530770 (w851296 w.A.tow058570 fun ω k => w398963 P (w136914 (X α)) ω + w541049 w654877 α ω k)
      (w851296 w.A.tow058570 (w541049 w654877 α)) := by
    rw [w044525]
    exact w462376 _ w752705 (w093696.1.w966344 w669738) (w047622.symm.mono (fun _ _ h => h) w669738)
  have h4 := w828581 (w851296 w.A.tow058570 fun ω k => w398963 P (w136914 (X α)) ω + w541049 w654877 α ω k) (S α (X α))
    ((n : ℝ≥0) • w851296 w.A.tow058570 (w659160 (Ω α) (v α) (X α)))
  have h5 := w828581 (w851296 w.A.tow058570 fun ω k => w398963 P (w136914 (X α)) ω + w541049 w654877 α ω k)
    (S α (X α) ⊞₂ (n : ℝ≥0) • w851296 w.A.tow058570 (w659160 (Ω α) (v α) (X α))) (w851296 w.A.tow058570 (w541049 w654877 α))
  unfold w788184
  linarith

theorem w337373 (hq : ∀ α, q α = Ω α * v α) (S : ∀ α, (w131897 → ZMod (q α)) → w.A.M.F)
    {X : ∀ α, w131897 → ZMod (q α)} {P n : ℕ} [NeZero P] {w654877 : w131897 → Fin n → σ → ZMod P}
    (w300802 : w369767 (v908891 (fun ω α => X α ω) w654877)) (α : σ) {κ₁ : ℝ}
    (hpos : -κ₁ ≤ w530770 (S α (X α)) (w851296 w.A.tow058570 (w659160 (Ω α) (v α) (X α)))) :
    (n : ℝ) * Real.log (v α) - κ₁ ≤
      w530770 (w851296 w.A.tow058570 (w659160 (Ω α) (v α) (X α))) (w788184 w Ω v S X w654877 α) := by
  obtain ⟨w093696, w752705, w047622⟩ := w926607 w300802 α
  have w693917 : w704569 (w659160 (Ω α) (v α) (X α)) (X α) := fun ω ω' h => by simp only [w659160, h]
  have w406998 := w967186 (hq α) w093696
  have hH : H (w659160 (Ω α) (v α) (X α)) = Real.log (v α) := by rw [w406998.H, ZMod.card]
  have h1 := w044525 (w851296 w.A.tow058570 (w659160 (Ω α) (v α) (X α))) (S α (X α))
  have h2 : w530770 (w851296 w.A.tow058570 (w659160 (Ω α) (v α) (X α)))
      ((n : ℝ≥0) • w851296 w.A.tow058570 (w659160 (Ω α) (v α) (X α))) = n * Real.log (v α) := by
    rw [w659468, w206583, w761826 w406998.1, hH]
    simp
  have h3 : w530770 (w851296 w.A.tow058570 (w659160 (Ω α) (v α) (X α))) (w851296 w.A.tow058570 (w541049 w654877 α)) = 0 :=
    (w878789 (w047622.mono w693917 (fun _ _ h => h))).2
  have h4 := w828581 (w851296 w.A.tow058570 (w659160 (Ω α) (v α) (X α))) (S α (X α))
    ((n : ℝ≥0) • w851296 w.A.tow058570 (w659160 (Ω α) (v α) (X α)))
  have h5 := w828581 (w851296 w.A.tow058570 (w659160 (Ω α) (v α) (X α)))
    (S α (X α) ⊞₂ (n : ℝ≥0) • w851296 w.A.tow058570 (w659160 (Ω α) (v α) (X α))) (w851296 w.A.tow058570 (w541049 w654877 α))
  unfold w788184
  linarith

omit [∀ α, NeZero (q α)] in
theorem w989171 {K : Type} [Field K] (W : w058570 K) (hK : ∃ a : K, a ≠ 0 ∧ a ≠ 1)
    [∀ α, NeZero (q α)] (hq : ∀ α, q α = Ω α * v α) {X : ∀ α, w131897 → ZMod (q α)} {P n : ℕ} [NeZero P]
    {w654877 : w131897 → Fin n → σ → ZMod P} (w300802 : w369767 (v908891 (fun ω α => X α ω) w654877)) (w233073 : σ → ℝ≥0) :
    w392675 W (w948005 P n Ω v X w654877) (Sum.elim (fun p => 1 - w233073 p.2) fun α => (n : ℝ≥0) * (1 - w233073 α)) =
      w381257 Finset.univ fun α => (1 - w233073 α) • w851296 W (fun ω k => w398963 P (w136914 (X α)) ω + w541049 w654877 α ω k) ⊞₂
        ((n : ℝ≥0) * (1 - w233073 α)) • w851296 W (w659160 (Ω α) (v α) (X α)) := by
  obtain ⟨w512847, -, -⟩ := w935594 hq w300802
  have hL := w512847.1
  have key : ∀ α, w392675 W (w948005 P n Ω v X w654877) ((1 - w233073 α) • ∑ k : Fin n, Pi.single (Sum.inl (k, α)) 1 +
      Pi.single (Sum.inr α) ((n : ℝ≥0) * (1 - w233073 α))) =
      (1 - w233073 α) • w851296 W (fun ω k => w398963 P (w136914 (X α)) ω + w541049 w654877 α ω k) ⊞₂
        ((n : ℝ≥0) * (1 - w233073 α)) • w851296 W (w659160 (Ω α) (v α) (X α)) := by
    intro α
    rw [w794198 W hK w512847 hL, w568908, w801805,
      ← w582714 W hK w512847 hL (fun k : Fin n => Sum.inl (k, α)) (fun a b h => by simpa using h)]
    rfl
  simp_rw [← key]
  rw [w685882 W hK w512847 hL]
  congr 1
  funext i
  rcases i with ⟨k, β⟩ | β
  · simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Sum.elim_inl]
    rw [Finset.sum_eq_single β]
    · rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hb
        simp [hb]
      · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  · simp [Finset.sum_apply, Pi.single_apply]

theorem w951626 (hq : ∀ α, q α = Ω α * v α) (S : ∀ α, (w131897 → ZMod (q α)) → w.A.M.F)
    (hS : ∀ α, Eqv (S α)) (hS0 : ∀ α X, w369767 X → (S α X).v463997 = 0) {X : ∀ α, w131897 → ZMod (q α)} (P : Nat.Primes)
    {n : ℕ} (hn : 1 ≤ n) {w654877 : w131897 → Fin n → σ → ZMod (P : ℕ)} (w300802 : w369767 (v908891 (fun ω α => X α ω) w654877))
    (w233073 : σ → ℝ≥0) (hsi : ∀ α, w233073 α ≤ 1) {T κ₁ : ℝ} (hκ₁ : 0 ≤ κ₁)
    (hT : ∀ α, Real.log ((P : ℕ) * q α) ≤ T)
    (hpos : ∀ α (Δ : Type) (Z : w131897 → Δ), Loc Z → H Z ≤ T → -κ₁ ≤ w530770 (S α (X α)) (w851296 w.A.tow058570 Z)) :
    ∑ α, (1 - (w233073 α : ℝ)) * (((n : ℝ) - 2) * Real.log P + (n : ℝ) ^ 2 * Real.log (v α) - 2 * n * κ₁) ≤
      w530770 (w.A.w420401 P (w381257 Finset.univ (w788184 w Ω v S X w654877)))
        (w392675 (w.A.res P) (w948005 (P : ℕ) n Ω v X w654877)
          (Sum.elim (fun p => 1 - w233073 p.2) fun α => (n : ℝ≥0) * (1 - w233073 α))) := by
  classical
  have hK : ∃ a : w637941 P, a ≠ 0 ∧ a ≠ 1 := by
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (w637941 P))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    exact ⟨a, ha⟩
  rw [w989171 (w.A.res P) hK hq w300802 w233073]
  refine le_trans ?_ (w667358 _ _ _)
  refine Finset.sum_le_sum fun α _ => ?_
  obtain ⟨w093696, _, _⟩ := w926607 w300802 α
  have w788170 := (w805150 w300802 α).1.1
  have w406998 := w967186 (hq α) w093696
  have w272961 : w704569 (fun ω k => w398963 (P : ℕ) (w136914 (X α)) ω + w541049 w654877 α ω k) (v908891 (X α) (w541049 w654877 α)) :=
    fun ω ω' h => by
      have h1 : X α ω = X α ω' := congrArg Prod.fst h
      have h2 : w541049 w654877 α ω = w541049 w654877 α ω' := congrArg Prod.snd h
      simp only [w398963, w136914, h1, h2]
  have w259312 : w704569 (w659160 (Ω α) (v α) (X α)) (v908891 (X α) (w541049 w654877 α)) := fun ω ω' h => by
    have h1 : X α ω = X α ω' := congrArg Prod.fst h
    simp only [w659160, h1]
  have w674706 : H (w659160 (Ω α) (v α) (X α)) ≤ T := by
    rw [w406998.H, ZMod.card]
    refine le_trans (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (v α))) ?_) (hT α)
    have w976298 : 1 ≤ Ω α := by
      rcases Nat.eq_zero_or_pos (Ω α) with h | h
      · exact absurd (by rw [hq α, h, zero_mul]) (NeZero.ne (q α))
      · exact h
    have hP : 1 ≤ (P : ℕ) := P.2.one_lt.le
    have : v α ≤ (P : ℕ) * q α := by
      rw [hq α]
      calc v α ≤ Ω α * v α := Nat.le_mul_of_pos_left _ w976298
        _ ≤ (P : ℕ) * (Ω α * v α) := Nat.le_mul_of_pos_left _ hP
    exact_mod_cast this
  have w038255 := w934199 w P (w381257 Finset.univ (w788184 w Ω v S X w654877))
    (w851296 w.A.tow058570 fun ω k => w398963 (P : ℕ) (w136914 (X α)) ω + w541049 w654877 α ω k)
  have w342257 := w934199 w P (w381257 Finset.univ (w788184 w Ω v S X w654877))
    (w851296 w.A.tow058570 (w659160 (Ω α) (v α) (X α)))
  rw [w691970 w P w788170] at w038255
  rw [w691970 w P w406998.1] at w342257
  have hb1 := w711509 w (Ω := Ω) (v := v) S hS w300802 α w272961
  have hb2 := w711509 w (Ω := Ω) (v := v) S hS w300802 α w259312
  have hc1 := w910812 w (Ω := Ω) (v := v) S hS w300802 α
  have w009678 := w337373 w hq S w300802 α (n := n) (w654877 := w654877) (hpos α _ _ w406998.1 w674706)
  have hb := w828581 (w.A.w420401 P (w381257 Finset.univ (w788184 w Ω v S X w654877)))
    ((1 - w233073 α) • w851296 (w.A.res P) fun ω k => w398963 (P : ℕ) (w136914 (X α)) ω + w541049 w654877 α ω k)
    (((n : ℝ≥0) * (1 - w233073 α)) • w851296 (w.A.res P) (w659160 (Ω α) (v α) (X α)))
  rw [w659468, w659468] at hb
  refine le_trans ?_ hb
  have hs : ((1 - w233073 α : ℝ≥0) : ℝ) = 1 - (w233073 α : ℝ) := by rw [NNReal.coe_sub (hsi α), NNReal.coe_one]
  have w344415 : (((n : ℝ≥0) * (1 - w233073 α) : ℝ≥0) : ℝ) = n * (1 - (w233073 α : ℝ)) := by
    rw [NNReal.coe_mul, hs, NNReal.coe_natCast]
  rw [hs, w344415]
  have h0 : 0 ≤ 1 - (w233073 α : ℝ) := sub_nonneg.mpr (by exact_mod_cast hsi α)
  have w143865 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have e1 := mul_le_mul_of_nonneg_left (le_trans hc1 (le_trans hb1 w038255)) h0
  have e2 := mul_le_mul_of_nonneg_left (le_trans w009678 (le_trans hb2 w342257)) (mul_nonneg w143865 h0)
  have w694113 := mul_nonneg (mul_nonneg h0 w143865) hκ₁
  nlinarith

end w883580.w101841
