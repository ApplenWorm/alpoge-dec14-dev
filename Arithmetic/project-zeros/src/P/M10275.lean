module
public import P.M93821
public import P.M40927
public import P.M38826
public import P.M70864
public import P.M48550
public import P.M44414
public import P.M59184
public import P.M44694

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400.w967668

open w883580 w357961 w357961.w080701 w903466 w920300.w502244 w920300.v307400

private theorem w794013 {σ : Type} [Fintype σ] [DecidableEq σ] {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)]
    [∀ α, Fintype (Δ α)] {A : w131897 → ∀ α, Γ α} {X : w131897 → ∀ α, Δ α} (h : w369767 (v908891 A X)) :
    (∀ α, w369767 fun o => (A o α, X o α)) ∧ w380137 fun α o => (A o α, X o α) := by
  have hu : w369767 (fun o (α : σ) => (A o α, X o α)) :=
    w369767.comp h (f := fun p α => (p.1 α, p.2 α))
      (w546029
        { toFun := fun p α => (p.1 α, p.2 α), invFun := fun f => (fun α => (f α).1, fun α => (f α).2),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl })
  exact w834876.1 hu

theorem w164263 (hS : w416668) (c₂ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl w776805 σ : Type} [Fintype Pl] [Fintype w776805] [Fintype σ] [DecidableEq σ] (e : w561867 Pl w776805 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      w780015 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.w514595 sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
    ∀ (sc₂ : w816080) (Q₂ : σ → ℕ) [∀ α, NeZero (Q₂ α)] (J₂ : ∀ α, w.w514595 sc₂ (Q₂ α) (st α)),
      sc₂.ω = sc.ω → sc₂.n = sc.n → sc₂.lo = sc.lo → sc₂.Y = sc.Y → sc.T ≤ sc₂.T → sc.e ≤ sc₂.e →
      sc₂.G = sc.G → sc₂.τ = sc.τ → ∀ c' : ℕ, c₀ ≤ c' → w111917 c' sc₂ g →
      (∀ α, (Q α : ℝ) * sc.T ^ c ≤ Q₂ α) → (∀ α, Real.log (Q₂ α) ≤ 2 * sc.T) →
      w152899 e Q₂ (H * (g.β * sc.T) ^ c) 1 →
    ∀ (B' : w131897 → Box Q) (Z : w131897 → Box N) (D : w131897 → Box Q₂), w369767 (fun o => (B' o, Z o, D o)) →
      dist ((w479061 e (fun α => (J α).tow223076.tow889322) u).Y (fun o => w961946 (B' o) (Z o)) ⊞₂
          w851296 w.A.tow058570 D)
        ((w479061 e (fun α => (J₂ α).tow223076.tow889322) u).Y
            (fun o => w961946 (D o + fun α => ((B' o α).val : ZMod (Q₂ α))) (Z o)) ⊞₂
          w851296 w.A.tow058570 D) ≤ (sc.T ^ c₂)⁻¹ := by
  classical
  refine ⟨8 * c₂ + 40, ?_⟩
  intro c hc w sc g hR w357647 Pl w776805 σ _ _ _ _ e st m l L q₀ N Q _ _ H w181343 J u hu sc₂ Q₂ _ J₂ hω hn hlo hY hT he
    hG₂ hτ c' hc' hR₂ hQ₂ w797581 w328243 B' Z D hU
  have w879478 : 100 ≤ sc.T := sc.w487912
  have w404670 : 0 < sc.T := by linarith
  have w857782 : 1 ≤ sc.T := by linarith
  set t : ℝ := (sc.T ^ c)⁻¹ with ht
  have w846707 : 0 ≤ t := by positivity
  have w706041 : 1 ≤ sc.T ^ c := one_le_pow₀ w857782
  have w038255 : t ≤ 1 := inv_le_one_of_one_le₀ w706041
  obtain ⟨hB', w070465, w974061⟩ := (w250976 (E := B') (E' := fun o => (Z o, D o))).1 hU
  obtain ⟨w512847, hD, w228806⟩ := (w250976 (E := Z) (E' := D)).1 w070465
  have hind : Indep (v908891 B' Z) D := (Indep.v084743 w974061 w228806).1
  have w182151 : w369767 (v908891 B' Z) := w250976.2 ⟨hB', w512847,
    w974061.mono (fun _ _ h => h) (fun o o' h => congrArg Prod.fst h)⟩
  set X₁ : w131897 → Box Q := fun o => e.w381272 u (w961946 (B' o) (Z o)) with hX₁
  set D' : w131897 → Box Q₂ := fun o => e.w381272 u (D o) with hD'
  set X₂ : w131897 → Box Q₂ := fun o => e.w381272 u (w961946 (D o + fun β => ((B' o β).val : ZMod (Q₂ β))) (Z o))
    with hX₂
  have w534626 : w369767 X₁ := w369767.comp (w369767.comp w182151 w876560) (e.w259327 u)
  have w914407 : w369767 D' := w369767.comp hD (e.w259327 u)
  have w925176 : w704569 X₁ (v908891 B' Z) := fun o o' h => by
    have h1 : B' o = B' o' := congrArg Prod.fst h
    have h2 : Z o = Z o' := congrArg Prod.snd h
    show e.w381272 u (w961946 (B' o) (Z o)) = e.w381272 u (w961946 (B' o') (Z o'))
    rw [h1, h2]
  have w848662 : w704569 D' D := fun o o' h => by
    show e.w381272 u (D o) = e.w381272 u (D o')
    rw [h]
  have w184031 : w704569 D D' := fun o o' h => (e.w381272 u).injective h
  have w226239 : Indep X₁ D' := hind.mono w925176 w848662
  have hDX : w369767 (v908891 D' X₁) := w250976.2 ⟨w914407, w534626, w226239.symm⟩
  obtain ⟨hcu, hci⟩ := w794013 hDX
  have w990503 := (w834876 (E := fun α o => D' o α)).1 w914407
  have w000902 := (w834876 (E := fun α o => X₁ o α)).1 w534626
  have w273649 : w369767 (v908891 D (v908891 B' Z)) := w250976.2 ⟨hD, w182151, hind.symm⟩
  have w386993 : w369767 (v908891 (fun o => D o + fun β => ((B' o β).val : ZMod (Q₂ β))) Z) := by
    obtain ⟨w975661, -, hi⟩ := w250976.1
      (w369767.w153800 w273649 (fun p : Box Q × Box N => fun β => ((p.1 β).val : ZMod (Q₂ β))))
    exact w250976.2 ⟨w975661, w512847, hi.mono (fun _ _ h => h) (fun _ _ h => congrArg Prod.snd h)⟩
  have w861297 : w369767 X₂ := w369767.comp (w369767.comp w386993 w876560) (e.w259327 u)
  have w844237 := (w834876 (E := fun α o => X₂ o α)).1 w861297
  have hT₂ : sc.T ≤ sc₂.T := hT
  have w534593 : 100 ≤ min (2 * sc.T) sc₂.T := le_min (by linarith) (by linarith)
  have w170223 : min (2 * sc.T) sc₂.T ≤ sc₂.T := min_le_right _ _
  let sc₃ : w816080 :=
    { ω := sc₂.ω, n := sc₂.n, T := min (2 * sc.T) sc₂.T, e := sc₂.e, τ := sc₂.τ, G := sc₂.G, lo := sc₂.lo,
      Y := sc₂.Y, w694196 := sc₂.w694196, w098468 := sc₂.w098468,
      w746105 := le_min (by rw [hn, hY]; linarith [sc.w746105]) sc₂.w746105,
      w487912 := w534593, w935568 := w170223.trans sc₂.w935568, w126749 := sc₂.w126749,
      w174030 := sc₂.w174030.trans (one_div_le_one_div_of_le (by linarith) w170223),
      w282656 := sc₂.w282656,
      w840497 := sc₂.w840497.trans (pow_le_pow_left₀ (div_nonneg sc₂.w126749.le (by linarith))
        (div_le_div_of_nonneg_left sc₂.w126749.le (by linarith) w170223) 4),
      w659948 := sc₂.w659948 }
  let w823778 : ∀ α, w.w514595 sc₃ (Q₂ α) (st α) := fun α =>
    { tow223076 := (J₂ α).tow223076, w321324 := (J₂ α).w321324, le_one := (J₂ α).le_one, supp := (J₂ α).supp,
      hat := (J₂ α).hat, w221366 := le_min (w797581 α) (J₂ α).w221366 }
  have w363802 : sc₃.τ = sc.τ := hτ
  have w239805 : sc.τ ≤ t := by
    have h1 : sc.e ≤ t := hR.1.1
    have he1 : sc.e ≤ 1 := sc.w174030.trans (by rw [div_le_one w404670]; linarith)
    have h2 : sc.e / sc.T ≤ sc.e := div_le_self sc.w126749.le w857782
    have h3 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T :=
      pow_le_of_le_one (div_nonneg sc.w126749.le w404670.le) (h2.trans he1) (by norm_num)
    linarith [sc.w840497]
  have hres : ∀ α, ∃ J' : w.w514595 sc₃ (Q α) (st α), J'.Y = (J α).Y := fun α =>
    w883580.w178017.w514595.v746314 w (J α) hω hn hlo hY (le_min (by linarith) hT₂) he (le_of_eq hG₂.symm) (le_of_eq hτ)
      (by show 10 * sc₂.Y ^ sc₂.n ≤ sc₂.τ * Q α; rw [hY, hn, hτ]; exact (J α).hat)
  choose w072758 w061976 using hres
  set W : ∀ α, w131897 → ZMod (Q₂ α) := fun α => v156606 (fun o => D' o α) (w136914 fun o => X₁ o α) with hW
  have w527015 : ∀ α, w369767 (W α) := fun α => by
    have hi : Indep (fun o => D' o α) (w136914 fun o => X₁ o α) :=
      ((w250976 (E := fun o => D' o α) (E' := fun o => X₁ o α)).1 (hcu α)).2.2.mono
        (fun o o' h => h) (fun o o' h => by simp only [w136914, h])
    exact w357961.w080701.v887503.w515275 (w990503.1 α) hi
  have hA : ∀ α, dist ((w823778 α).Y (W α) ⊞₂ w851296 w.A.tow058570 (fun o => D' o α))
      ((w072758 α).Y (fun o => X₁ o α) ⊞₂ w851296 w.A.tow058570 (fun o => D' o α)) ≤
      50 * sc₃.e + 4 * w176568 (t + sc₃.τ) sc₃.T := fun α => by
    have hXD : Indep (fun o => X₁ o α) (fun o => D' o α) :=
      ((w250976 (E := fun o => D' o α) (E' := fun o => X₁ o α)).1 (hcu α)).2.2.symm
    have hDiv : Indep (fun o => D' o α) (w136914 fun o => X₁ o α) :=
      hXD.symm.mono (fun o o' h => h) (fun o o' h => by simp only [w136914, h])
    have w307765 : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
    have w201064 : (0 : ℝ) < Q₂ α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q₂ α))
    have hcard : (Fintype.card (ZMod (Q₂ α)) : ℝ) ≤ Real.exp sc₃.T := by
      rw [ZMod.card]
      calc (Q₂ α : ℝ) = Real.exp (Real.log (Q₂ α)) := (Real.exp_log w201064).symm
        _ ≤ Real.exp sc₃.T := Real.exp_le_exp.2 ((w823778 α).w221366)
    have w242663 : t + sc₃.τ ≤ 1 / 2 := by
      have : t ≤ 1 / 100 := by
        rw [ht]; exact (inv_anti₀ (by norm_num) (le_trans w879478 (le_self_pow₀ w857782 (by omega)))).trans
          (by norm_num)
      rw [w363802]; linarith
    refine w920300.w648824.w406974.w189648 w (w823778 α) (w072758 α) (c := fun o => D' o α)
      (w990503.1 α).1 hcard (w000902.1 α) hXD (fun d => ((d.val : ℕ) : ℤ)) (w527015 α) w242663 ?_
    have w069565 := w401992 (X := fun o => D' o α) (V := w136914 fun o => X₁ o α) (w990503.1 α) hDiv (m := Q α)
      (fun o => by
        have h1 : ((X₁ o α).val : ℝ) < Q α := by exact_mod_cast ZMod.val_lt (X₁ o α)
        simp only [w136914]
        rw [abs_of_nonneg (by positivity)]
        push_cast
        exact h1.le)
    have hle : (Q α : ℝ) / Q₂ α ≤ t := by
      rw [div_le_iff₀ w201064, ht, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      exact hQ₂ α
    exact w069565.trans hle
  have w195375 : 1 ≤ g.β := w706041.trans hR.2.2.2.1
  have hN' : ∀ α, (N α : ℝ) ≤ t * Q α := fun α => by
    rw [ht, inv_mul_eq_div, le_div_iff₀ (by positivity)]; exact w181343.w118401 α
  have hQ' : ∀ α, (Q α : ℝ) ≤ t * Q₂ α := fun α => by
    rw [ht, inv_mul_eq_div, le_div_iff₀ (by positivity)]; exact hQ₂ α
  have w427851 : ∀ π, |(u : ℝ)| * Q (e.lo π) ≤ t * Q (e.up π) := fun π => by
    have h1 := w181343.w833329 π
    have w813904 : sc.T ^ c ≤ (g.β * sc.T) ^ c :=
      pow_le_pow_left₀ w404670.le (le_mul_of_one_le_left w404670.le w195375) c
    have hQl : (0 : ℝ) ≤ Q (e.lo π) := Nat.cast_nonneg _
    rw [ht, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have w152520 : 0 ≤ H := by linarith [w181343.w587268]
    calc |(u : ℝ)| * Q (e.lo π) * sc.T ^ c ≤ H * Q (e.lo π) * (g.β * sc.T) ^ c :=
          mul_le_mul (mul_le_mul_of_nonneg_right hu hQl) w813904 (by positivity) (mul_nonneg w152520 hQl)
      _ = H * (g.β * sc.T) ^ c * 1 * Q (e.lo π) := by ring
      _ ≤ Q (e.up π) := h1
  have w428733 : 4 * t ≤ 1 / 4 := by
    have : t ≤ 1 / 100 := by
      rw [ht]; exact (inv_anti₀ (by norm_num) (le_trans w879478 (le_self_pow₀ w857782 (by omega)))).trans
        (by norm_num)
    linarith
  have hB : ∀ α, dist ((w823778 α).Y (W α)) ((w823778 α).Y (fun o => X₂ o α)) ≤
      20 * sc₃.e + 20 * w176568 (2 * (4 * t) + 2 * sc₃.τ) sc₃.T := fun α =>
    w883580.w178017.w514595.w979577 w (w823778 α) (w823778 α) (w527015 α) (w844237.1 α) w428733
      (w920300.w462147.w438752 e u w846707 hN' hQ' w427851 hU α)
  have hF : w851296 w.A.tow058570 D = w381257 Finset.univ fun α => w851296 w.A.tow058570 fun o => D' o α := by
    rw [w883580.w572385.w148087 w184031 w848662]
    exact (w950493 w.A w990503.2 fun α => (w990503.1 α).1).symm
  set x : σ → w.A.M.F := fun α => (J α).Y fun o => X₁ o α with hx
  set y : σ → w.A.M.F := fun α => (J₂ α).Y (W α) with hy
  set z : σ → w.A.M.F := fun α => (J₂ α).Y fun o => X₂ o α with hz
  set f : σ → w.A.M.F := fun α => w851296 w.A.tow058570 fun o => D' o α with hf
  have hgoal : dist ((w479061 e (fun α => (J α).tow223076.tow889322) u).Y (fun o => w961946 (B' o) (Z o)) ⊞₂
        w851296 w.A.tow058570 D)
      ((w479061 e (fun α => (J₂ α).tow223076.tow889322) u).Y
          (fun o => w961946 (D o + fun α => ((B' o α).val : ZMod (Q₂ α))) (Z o)) ⊞₂
        w851296 w.A.tow058570 D) =
      dist (w381257 Finset.univ x ⊞₂ w381257 Finset.univ f) (w381257 Finset.univ z ⊞₂ w381257 Finset.univ f) := by
    rw [hF]; rfl
  rw [hgoal]
  set w975236 : ∀ α, w131897 → ZMod (Q₂ α) × ZMod (Q α) := fun α o => (D' o α, X₁ o α) with w123109
  have hmem : ∀ α, x α ∈ w816920 w.A (w975236 α) ∧ y α ∈ w816920 w.A (w975236 α) ∧
      f α ∈ w816920 w.A (w975236 α) := by
    intro α
    refine ⟨⟨((J α).fix _ (w000902.1 α)).mono fun o o' h => congrArg Prod.snd h, (J α).mean _ (w000902.1 α)⟩,
      ⟨((J₂ α).fix _ (w527015 α)).mono fun o o' h => ?_, (J₂ α).mean _ (w527015 α)⟩,
      ⟨(w866599 (w990503.1 α).1).mono fun o o' h => congrArg Prod.fst h, ?_⟩⟩
    · have h1 : D' o α = D' o' α := congrArg Prod.fst h
      have h2 : X₁ o α = X₁ o' α := congrArg Prod.snd h
      simp only [hW, v156606, w136914, h1, h2]
    · simpa using w889322.w187570 (w := w) (1 : ℝ≥0) _ (w990503.1 α)
  have hxf : ∀ α, x α ⊞₂ f α ∈ w816920 w.A (w975236 α) := fun α =>
    ⟨w357961.w080701.w181844.w005887 (hmem α).1.1 (hmem α).2.2.1, by
      rw [w560912.w115079, (hmem α).1.2, (hmem α).2.2.2, add_zero]⟩
  have hyf : ∀ α, y α ⊞₂ f α ∈ w816920 w.A (w975236 α) := fun α =>
    ⟨w357961.w080701.w181844.w005887 (hmem α).2.1.1 (hmem α).2.2.1, by
      rw [w560912.w115079, (hmem α).2.1.2, (hmem α).2.2.2, add_zero]⟩
  have hxy := (w734171 w.A hci hxf hyf).1
  rw [← (w734171 w.A hci (fun α => (hmem α).1) (fun α => (hmem α).2.2)).2,
    ← (w734171 w.A hci (fun α => (hmem α).2.1) (fun α => (hmem α).2.2)).2] at hxy
  set M : ℝ := (Fintype.card σ : ℝ) with hM
  set b₁ : ℝ := 50 * sc₃.e + 4 * w176568 (t + sc₃.τ) sc₃.T with hb₁
  set b₂ : ℝ := 20 * sc₃.e + 20 * w176568 (2 * (4 * t) + 2 * sc₃.τ) sc₃.T with hb₂
  have w290671 : 0 ≤ b₁ := by
    have := sc₂.w126749
    have : 0 ≤ w176568 (t + sc₃.τ) sc₃.T := Real.sqrt_nonneg _
    show 0 ≤ 50 * sc₂.e + 4 * w176568 (t + sc₃.τ) sc₃.T
    positivity
  have w110546 : dist (w381257 Finset.univ x ⊞₂ w381257 Finset.univ f) (w381257 Finset.univ y ⊞₂ w381257 Finset.univ f) ≤
      √M * b₁ := by
    have hsq : dist (w381257 Finset.univ x ⊞₂ w381257 Finset.univ f) (w381257 Finset.univ y ⊞₂ w381257 Finset.univ f) ^ 2 ≤
        (√M * b₁) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hxy]
      calc ∑ α, dist (x α ⊞₂ f α) (y α ⊞₂ f α) ^ 2 ≤ ∑ _α : σ, b₁ ^ 2 :=
            Finset.sum_le_sum fun α _ => by
              refine pow_le_pow_left₀ dist_nonneg ?_ 2
              have h := hA α
              rw [w061976 α] at h
              rw [dist_comm]
              exact h
        _ = M * b₁ ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq (by positivity)] at h
  have w469865 : dist (w381257 Finset.univ y ⊞₂ w381257 Finset.univ f) (w381257 Finset.univ z ⊞₂ w381257 Finset.univ f) ≤
      M * b₂ := by
    refine (w933315 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (w121177 _ _ _).trans ?_
    calc ∑ α, dist (y α) (z α) ≤ ∑ _α : σ, b₂ := Finset.sum_le_sum fun α _ => hB α
      _ = M * b₂ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have w463283 : M ≤ sc.T := by
    have h1 := w181343.card_le
    have h2 : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
    rw [Real.rpow_one] at h2
    exact h1.trans h2
  have he₂ : sc₂.e ≤ (sc.T ^ c')⁻¹ :=
    hR₂.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_left₀ w404670.le hT₂ c'))
  have hnum := w920300.w462147.w417004 (T := sc.T) (T₃ := sc₃.T) (M := M) (e₂ := sc₂.e) (τ := sc.τ) c c₂ c' hc hc' w879478
    (by show (0 : ℝ) ≤ min (2 * sc.T) sc₂.T; linarith) (min_le_left _ _) w463283
    sc₂.w126749.le he₂ sc.w282656.le w239805
  have hb : √M * b₁ + M * b₂ = √M * (50 * sc₂.e + 4 * w176568 ((sc.T ^ c)⁻¹ + sc.τ) sc₃.T) +
      M * (20 * sc₂.e + 20 * w176568 (2 * (4 * (sc.T ^ c)⁻¹) + 2 * sc.τ) sc₃.T) := by
    rw [hb₁, hb₂, w363802]
  calc dist (w381257 Finset.univ x ⊞₂ w381257 Finset.univ f) (w381257 Finset.univ z ⊞₂ w381257 Finset.univ f)
      ≤ dist (w381257 Finset.univ x ⊞₂ w381257 Finset.univ f) (w381257 Finset.univ y ⊞₂ w381257 Finset.univ f) +
        dist (w381257 Finset.univ y ⊞₂ w381257 Finset.univ f) (w381257 Finset.univ z ⊞₂ w381257 Finset.univ f) :=
        dist_triangle _ _ _
    _ ≤ √M * b₁ + M * b₂ := add_le_add w110546 w469865
    _ ≤ (sc.T ^ c₂)⁻¹ := by rw [hb]; exact hnum

end w920300.v307400.w967668
