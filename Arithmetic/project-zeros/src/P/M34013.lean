module

public import P.M48366
public import P.M04396
public import P.M08298
public import P.M67785
public import P.M42848

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w648824.w184827

open w883580 w357961 w357961.w080701 w357961.w080701.w063112 w903466 w920300.v477383 w920300.w648824

variable {w : w883580.w178017} {sc : w816080}

variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem w194962 {q w806956 q' : ℕ} [NeZero q] [NeZero w806956] [NeZero q'] (w202878 : q' ≤ w806956) (a : ZMod q)
    (x : ZMod q') (d : ZMod w806956) (hxd : x.val ≤ d.val) :
    a - (((d - ((x.val : ℕ) : ZMod w806956)).val : ℕ) : ZMod q) = a + ((x.val : ℕ) : ZMod q) - ((d.val : ℕ) : ZMod q) := by
  have w702711 : x.val < w806956 := lt_of_lt_of_le (ZMod.val_lt x) w202878
  have w573381 : (((x.val : ℕ) : ZMod w806956)).val = x.val := ZMod.val_natCast_of_lt w702711
  have hle : (((x.val : ℕ) : ZMod w806956)).val ≤ d.val := by rw [w573381]; exact hxd
  rw [ZMod.val_sub hle, w573381, Nat.cast_sub hxd]
  ring

private theorem w173672 {w806956 : ℕ} [NeZero w806956] (b : ℕ) {E : w131897 → ZMod w806956} (hE : w369767 E) :
    v780494 (fun o => (E o).val < b) ≤ (b : ℝ) / w806956 := by
  rw [w134808 hE (fun d : ZMod w806956 => d.val < b)]
  unfold w932335.v780494
  rw [ZMod.card]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hinj : Set.InjOn (fun d : ZMod w806956 => d.val) (Finset.univ.filter fun d : ZMod w806956 => d.val < b) :=
    fun x _ y _ h => ZMod.val_injective w806956 h
  have h := Finset.card_le_card_of_injOn (fun d : ZMod w806956 => d.val) (t := Finset.range b)
    (fun d hd => by simpa using (Finset.mem_filter.1 hd).2) hinj
  have h' : (Finset.univ.filter fun d : ZMod w806956 => d.val < b).card ≤ b := by simpa using h
  have h'' := (Nat.cast_le (α := ℝ)).2 h'
  convert h'' using 3
  ext d
  simp

private theorem w743860 {sc : w816080} (hT : w841544 sc) {G n x : ℝ} (hn : 0 ≤ n)
    (hx : x ^ 2 ≤ G + n * (1 / sc.T)) : x ≤ √G + w729643 sc / 2 * √n := by
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have hc0 : 0 ≤ w729643 sc := by
    unfold w729643 v670591
    exact Real.rpow_nonneg w404670.le _
  have w915672 : w729643 sc ^ 2 = sc.T ^ (-(2 / 27 : ℝ)) := by
    unfold w729643 v670591
    rw [← Real.rpow_natCast, ← Real.rpow_mul w404670.le]
    norm_num
  have w626904 : (84 : ℝ) ≤ sc.T ^ (1 / 5 : ℝ) := by
    have h5 : (84 : ℝ) ^ (5 : ℕ) ≤ sc.T :=
      le_trans (le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10)
        (by norm_num : (10 : ℕ) ≤ 5000))) hT.1
    have h := Real.rpow_le_rpow (by positivity) h5 (by norm_num : (0 : ℝ) ≤ 1 / 5)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((5 : ℕ) : ℝ) * (1 / 5) = 1 by norm_num, Real.rpow_one] at h
  have hb : sc.T ^ (1 / 5 : ℝ) ≤ sc.T ^ (25 / 27 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have hsplit : sc.T ^ (-(2 / 27 : ℝ)) = sc.T ^ (-1 : ℝ) * sc.T ^ (25 / 27 : ℝ) := by
    rw [← Real.rpow_add w404670]; norm_num
  have hinv : 1 / sc.T = sc.T ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
  have w179835 : 0 ≤ sc.T ^ (-1 : ℝ) := Real.rpow_nonneg w404670.le _
  have w251034 : 1 / sc.T ≤ (w729643 sc / 2) ^ 2 := by
    rw [div_pow, w915672, hsplit, hinv]
    have h := mul_le_mul_of_nonneg_left (w626904.trans hb) w179835
    linarith
  set c := w729643 sc / 2 with hc
  have w697155 : 0 ≤ c := by rw [hc]; positivity
  have hsn := Real.sq_sqrt hn
  have w535010 := Real.sqrt_nonneg n
  have w615067 := Real.sqrt_nonneg G
  have w912953 : G ≤ √G ^ 2 := by
    rcases le_or_gt 0 G with w736210 | w736210
    · rw [Real.sq_sqrt w736210]
    · rw [Real.sqrt_eq_zero_of_nonpos w736210.le]; nlinarith
  have h1 : n * (1 / sc.T) ≤ n * c ^ 2 := mul_le_mul_of_nonneg_left w251034 hn
  have h2 : 0 ≤ √G * (c * √n) := mul_nonneg w615067 (mul_nonneg w697155 w535010)
  have w354342 : (√G + c * √n) ^ 2 = √G ^ 2 + 2 * (√G * (c * √n)) + c ^ 2 * √n ^ 2 := by ring
  have w036682 : x ^ 2 ≤ (√G + c * √n) ^ 2 := by
    rw [w354342, hsn]
    nlinarith
  exact abs_le_of_sq_le_sq' w036682 (by positivity) |>.2

private theorem w996483 {w : w883580.w178017} {sc : w816080} {w806956 : σ → ℕ} [∀ α, NeZero (w806956 α)]
    {p' : σ → ℕ → ℝ → ℝ≥0} {ζ : ∀ α, w551197 w sc (w806956 α) (p' α)} (hζ : ∀ α, w464626 (ζ α))
    {E : w131897 → ∀ α, ZMod (w806956 α)} (hE : w369767 E) :
    w225675 ((w889322.v361912 fun α => (ζ α).tow889322).Y E) ^ 2 ≤
      ∑ α, w081091 sc.n (p' α) (p' α) + Fintype.card σ * (1 / sc.T) := by
  have hDs := (w834876 (E := fun α o => E o α)).1 hE
  have mZ : ∀ α, (ζ α).Y (fun o => E o α) ∈ w816920 w.A (fun o => E o α) :=
    fun α => ⟨(ζ α).tow889322.fix _ (hDs.1 α), (ζ α).tow889322.mean _ (hDs.1 α)⟩
  have hZ2 : w225675 ((w889322.v361912 fun α => (ζ α).tow889322).Y E) ^ 2 = ∑ α, w225675 ((ζ α).Y fun o => E o α) ^ 2 := by
    rw [← w206583]
    simp only [← w206583]
    exact w662499.w448256 hDs.2 mZ mZ
  have w410157 : ∀ α, w225675 ((ζ α).Y fun o => E o α) ^ 2 ≤ w081091 sc.n (p' α) (p' α) + 1 / sc.T := fun α => by
    have h := (hζ α).w803044 _ (hDs.1 α)
    rw [abs_le] at h
    linarith [h.2]
  rw [hZ2]
  refine (Finset.sum_le_sum fun α _ => w410157 α).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem w825582 (hT : w841544 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {w219439 : ℝ} (w285842 : 1 ≤ w219439)
    (w682156 : w219439 ≤ sc.T ^ (1 / 1000 : ℝ)) {q D q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (D α)]
    [∀ α, NeZero (q' α)] {p' : σ → ℕ → ℝ → ℝ≥0} {δ' S Λ e₀ : ℝ}
    (w591310 : ∀ α, w081091 sc.n (p' α) (p' α) ≤ w219439 ^ 2)
    (w202878 : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ D α) (w221092 : ∀ α, (D α : ℝ) * sc.T ^ 4 ≤ q α)
    (v : w889322 w (∀ α, ZMod (q α)))
    (w865778 : ∀ X : w131897 → ∀ α, ZMod (q α), w369767 X → w225675 (v.Y X) ≤ sc.T ^ (1 / 2 : ℝ))
    {w791557 : ∀ α, w551197 w sc (D α) (p' α)} (w441292 : ∀ α, w464626 (w791557 α))
    (hle : Le w961946 v (w889322.v361912 fun α => (w791557 α).tow889322) (δ' * √(Fintype.card σ))) (w245098 : v974137 v S Λ e₀)
    {X : w131897 → ∀ α, ZMod (q' α)} (hX : w369767 X) :
    w225675 ((v243971 1 q' v).Y X) ≤ √(∑ α, w081091 sc.n (p' α) (p' α)) +
      ((δ' + w729643 sc / 2) * √(Fintype.card σ) + e₀ + Λ * w001460 (Fintype.card σ * (sc.T ^ 4)⁻¹) S) := by
  classical
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w216720 : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ w857782
  have w664501 : ∀ α, q' α ≤ D α := fun α => by
    have h1 := w202878 α
    have h3 : (q' α : ℝ) ≤ q' α * sc.T ^ 4 := le_mul_of_one_le_right (Nat.cast_nonneg _) w216720
    exact_mod_cast h3.trans h1
  obtain ⟨w385141, w575570, hDX⟩ := w264918 (∀ α, ZMod (D α)) hX.1
  obtain ⟨A₁, hA₁, w372942⟩ := w264918 (∀ α, ZMod (q α)) (Loc.v908891 hX.1 w575570.1)
  have w493827 : w369767 (v908891 X A₁) :=
    w250976.2 ⟨hX, hA₁, (Indep.mono w372942 (w656511 A₁) (w918754 X w385141)).symm⟩
  have w345029 : w369767 (v908891 A₁ (v908891 X w385141)) := w250976.2 ⟨hA₁, w250976.2 ⟨hX, w575570, hDX.symm⟩, w372942⟩
  set w274932 : w131897 → ∀ α, ZMod (q α) := fun o => w961946 (A₁ o) (X o) with w834724
  have w204982 := Indep.w381272 hA₁ w372942
    (fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (D α)) => Equiv.addRight fun α => (((p.1 α).val : ℕ) : ZMod (q α)))
  have hAa : w369767 w274932 := w204982.1
  have w982669 : Indep w274932 w385141 := Indep.mono w204982.2 (w656511 _) (w240671 X w385141)
  have w994631 : w369767 (fun o => (w274932 o, w385141 o)) := w250976.2 ⟨hAa, w575570, w982669⟩
  set F' : w.A.M.F := (1 : ℝ≥0) • w851296 w.A.tow058570 A₁ with hF'
  set u : w.A.M.F := (v243971 1 q' v).Y X with w428303
  have w573381 : u = w831599 X (v.Y w274932 ⊞₂ F') := by
    show (push (w690944 1 q' v)).Y X = _
    rw [w870069 _ X A₁ w493827]
    rfl
  have w506213 : w521195 u := w518011 ((v243971 1 q' v).mean X hX)
  have huF : v050344 X u := (v243971 1 q' v).fix X hX
  have hcone := w140289 (X := w.A.M.F) X
  have hsq : w530770 (v.Y w274932 ⊞₂ F') u = w225675 u ^ 2 := by
    rw [w573381]
    exact (w303733 (w848504.w014900 hcone.1 hcone.2) hcone.1.smul _).1
  set w660206 : w.A.M.F := (w889322.v361912 fun α => (w791557 α).tow889322).Y w385141 with w103625
  have w364670 : w521195 w660206 := w518011 ((w889322.v361912 fun α => (w791557 α).tow889322).mean w385141 w575570)
  have w110550 : v050344 w385141 w660206 := (w889322.v361912 fun α => (w791557 α).tow889322).fix w385141 w575570
  have w772130 : w530770 u w660206 = 0 := w145035 hDX.symm w506213 huF w110550
  have w563147 : w225675 u ^ 2 ≤ w530770 u ((v.Y w274932 ⊞₂ F') ⊞₂ w660206) := by
    have h := w828581 u (v.Y w274932 ⊞₂ F') w660206
    rw [w772130, w044525, hsq] at h
    linarith
  have w325475 : Indep w385141 (v908891 A₁ X) :=
    ((Indep.v084743 w372942 hDX.symm).1).symm
  have w092181 : v050344 (v908891 A₁ X) (v.Y w274932) :=
    (v.fix w274932 hAa).mono (w733382 (v908891 A₁ X) fun p => w961946 p.1 p.2)
  have w881040 : v050344 (v908891 A₁ X) F' :=
    w849039.w979112 ((w866599 hA₁.1).mono (w918754 A₁ X)) 1
  have w999074 : (v.Y w274932 ⊞₂ F') ⊞₂ w660206 = (v.Y w274932 ⊞₂ w660206) ⊞₂ F' := by
    have h := (w408906 w325475 w364670 w110550 w092181 w881040).2
    rw [w661912, h, w661912 w660206]
  set act' : (∀ α, ZMod (q α)) → (∀ α, ZMod (D α)) → ∀ α, ZMod (q α) :=
    fun a d α => a α - (((d α).val : ℕ) : ZMod (q α)) with w640850
  have hle' : Le act' v (w889322.v361912 fun α => (w791557 α).tow889322) (δ' * √(Fintype.card σ)) :=
    w842262 hle (fun a d => by funext α; simp [act', w961946]) (fun a d => by funext α; simp [act', w961946])
  set X₁ : w131897 → ∀ α, ZMod (q α) := fun o => act' (w274932 o) (w385141 o) with w152874
  have w110546 : dist (v.Y w274932 ⊞₂ w660206) (v.Y X₁ ⊞₂ w660206) ≤ δ' * √(Fintype.card σ) := hle'.2 w274932 w385141 w994631
  have w534626 : w369767 X₁ := by
    have h := (Indep.w381272 hA₁ w372942 (fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (D α)) =>
      Equiv.addRight fun α => (((p.1 α).val : ℕ) : ZMod (q α)) - (((p.2 α).val : ℕ) : ZMod (q α)))).1
    have he : X₁ = fun o => (Equiv.addRight fun α => (((X o α).val : ℕ) : ZMod (q α)) -
        (((w385141 o α).val : ℕ) : ZMod (q α))) (A₁ o) := by
      funext o α
      simp only [X₁, act', w274932, w961946, Equiv.coe_addRight, Pi.add_apply]
      ring
    rw [he]
    exact h
  set w774675 : w131897 → ∀ α, ZMod (D α) := fun o α => w385141 o α - (((X o α).val : ℕ) : ZMod (D α)) with w843308
  have w289761 : w369767 (v908891 w774675 X) :=
    w369767.w381272 (w250976.2 ⟨w575570, hX, hDX⟩) (fun x : ∀ α, ZMod (q' α) =>
      Equiv.subRight fun α => (((x α).val : ℕ) : ZMod (D α)))
  have w717609 : Indep X w774675 := (w250976.1 w289761).2.2.symm
  have w809716 : Indep A₁ (v908891 X w774675) :=
    Indep.mono w372942 (w656511 A₁) (w733382 (v908891 X w385141) fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (D α)) =>
      (p.1, fun α => p.2 α - (((p.1 α).val : ℕ) : ZMod (D α))))
  have w693247 : Indep X (v908891 A₁ w774675) := (Indep.v084743 w809716 w717609).2
  set X₂ : w131897 → ∀ α, ZMod (q α) := fun o => act' (A₁ o) (w774675 o) with w360695
  have w861297 : w369767 X₂ :=
    (Indep.w381272 hA₁ w809716 (fun p : (∀ α, ZMod (q' α)) × (∀ α, ZMod (D α)) =>
      Equiv.subRight fun α => (((p.2 α).val : ℕ) : ZMod (q α)))).1
  have w202556 : ∀ α, w369767 fun o => w385141 o α := ((w834876 (E := fun α o => w385141 o α)).1 w575570).1
  have hsub : {o | X₁ o ≠ X₂ o} ⊆ ⋃ α, {o | (w385141 o α).val < q' α} := by
    intro o ho
    by_contra hno
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hno
    apply ho
    funext α
    have hxd : (X o α).val ≤ (w385141 o α).val := ((ZMod.val_lt (X o α)).le).trans (hno α)
    simp only [X₁, X₂, act', w274932, w774675, w961946]
    rw [w194962 (w664501 α) (A₁ o α) (X o α) (w385141 o α) hxd]
  have hτ : ∀ α, (q' α : ℝ) / D α ≤ (sc.T ^ 4)⁻¹ := fun α => by
    have hD0 : (0 : ℝ) < D α := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
    rw [div_le_iff₀ hD0, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    exact w202878 α
  have hpr : v780494 (fun o => X₁ o ≠ X₂ o) ≤ Fintype.card σ * (sc.T ^ 4)⁻¹ := by
    calc v780494 (fun o => X₁ o ≠ X₂ o) ≤ w682678.real (⋃ α, {o | (w385141 o α).val < q' α}) :=
          measureReal_mono hsub
      _ ≤ ∑ α, w682678.real {o | (w385141 o α).val < q' α} := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _α : σ, (sc.T ^ 4)⁻¹ := Finset.sum_le_sum fun α _ =>
          (w173672 (q' α) (w202556 α)).trans (hτ α)
      _ = Fintype.card σ * (sc.T ^ 4)⁻¹ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hτ1 : (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ ≤ 1 := by
    have h4 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ 4 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    exact hσ.trans h4
  have w768060 := w245098 X₁ X₂ w534626 w861297 _ (by positivity) hτ1 hpr
  have w971089 : v050344 (v908891 A₁ w774675) (v.Y X₂) :=
    (v.fix X₂ w861297).mono (w733382 (v908891 A₁ w774675) fun p => act' p.1 p.2)
  have w959994 : v050344 (v908891 A₁ w774675) F' :=
    w849039.w979112 ((w866599 hA₁.1).mono (w918754 A₁ w774675)) 1
  have w458530 : w530770 u (v.Y X₂ ⊞₂ F') = 0 := w145035 w693247 w506213 huF (w849039.w005887 w971089 w959994)
  have w143579 : dist ((v.Y w274932 ⊞₂ w660206) ⊞₂ F') ((v.Y X₁ ⊞₂ w660206) ⊞₂ F') ≤ δ' * √(Fintype.card σ) := by
    refine (w933315 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact w110546
  have w600512 : dist ((v.Y X₁ ⊞₂ w660206) ⊞₂ F') ((v.Y X₂ ⊞₂ w660206) ⊞₂ F') ≤
      e₀ + Λ * w001460 (Fintype.card σ * (sc.T ^ 4)⁻¹) S := by
    refine (w933315 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (w933315 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact w768060
  have w385885 : dist ((v.Y X₂ ⊞₂ w660206) ⊞₂ F') (v.Y X₂ ⊞₂ F') ≤ w225675 w660206 := by
    refine (w933315 _ _ _ _).trans ?_
    rw [dist_self, add_zero, dist_comm, w809199]
  have hdist : dist ((v.Y w274932 ⊞₂ w660206) ⊞₂ F') (v.Y X₂ ⊞₂ F') ≤ δ' * √(Fintype.card σ) +
      (e₀ + Λ * w001460 (Fintype.card σ * (sc.T ^ 4)⁻¹) S) + w225675 w660206 :=
    (dist_triangle _ _ _).trans (add_le_add ((dist_triangle _ _ _).trans (add_le_add w143579 w600512)) w385885)
  have hlip := w000746 u ((v.Y w274932 ⊞₂ w660206) ⊞₂ F') (v.Y X₂ ⊞₂ F')
  rw [w458530, sub_zero] at hlip
  rw [w999074] at w563147
  have w357060 : w225675 w660206 ≤ √(∑ α, w081091 sc.n (p' α) (p' α)) + w729643 sc / 2 * √(Fintype.card σ) := by
    exact w743860 hT (Nat.cast_nonneg _) (w996483 w441292 w575570)
  set R := δ' * √(Fintype.card σ) + (e₀ + Λ * w001460 (Fintype.card σ * (sc.T ^ 4)⁻¹) S) + w225675 w660206 with hR
  have w221876 : 0 ≤ R := dist_nonneg.trans hdist
  have hu0 := w603083 u
  have w137697 : w225675 u ≤ R := by
    have h2 : w225675 u ^ 2 ≤ w225675 u * R :=
      w563147.trans (hlip.trans (mul_le_mul_of_nonneg_left hdist hu0))
    nlinarith
  have hfin : R ≤ √(∑ α, w081091 sc.n (p' α) (p' α)) +
      ((δ' + w729643 sc / 2) * √(Fintype.card σ) + e₀ + Λ * w001460 (Fintype.card σ * (sc.T ^ 4)⁻¹) S) := by
    rw [hR]
    nlinarith [w357060]
  exact w137697.trans hfin

end w920300.w648824.w184827
