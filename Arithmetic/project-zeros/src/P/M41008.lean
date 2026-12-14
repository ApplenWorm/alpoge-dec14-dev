module

public import P.M91226
public import P.M42600
public import P.M79289
public import P.M28357
public import P.M37773

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace w920300.v705012.w552089
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w920300.v705012 w883580.Field.w865716

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def w931078 {w : w178017 L} (G : w865716 (w.v072991 1) w.w809109) (j : ℕ) (hj : j < G.N) : w865716 (w.v072991 1) w.w809109 :=
  { G with
    R := G.w007812 j
    w007812 := fun i => if i = j then G.R else G.w007812 i
    w405995 := by
      let J : Fin G.N := ⟨j, hj⟩
      have h := w063112.w523873 G.w405995
        { toFun := fun t => (t.1, t.2.1, (t.2.2.2 J).1,
            fun i => (if i = J then t.2.2.1 else (t.2.2.2 i).1, (t.2.2.2 i).2))
          invFun := fun t => (t.1, t.2.1, (t.2.2.2 J).1,
            fun i => (if i = J then t.2.2.1 else (t.2.2.2 i).1, (t.2.2.2 i).2))
          left_inv := fun t => by
            rcases t with ⟨x, z, r, w001209⟩
            refine Prod.ext rfl (Prod.ext rfl (Prod.ext (by simp) (funext fun i => ?_)))
            by_cases hi : i = J
            · subst hi; simp
            · simp [hi]
          right_inv := fun t => by
            rcases t with ⟨x, z, r, w001209⟩
            refine Prod.ext rfl (Prod.ext rfl (Prod.ext (by simp) (funext fun i => ?_)))
            by_cases hi : i = J
            · subst hi; simp
            · simp [hi] }
      convert h using 1
      funext ω
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun i => ?_)))
      by_cases hi : (i : ℕ) = j
      · have w028466 : i = J := Fin.ext hi
        simp [hi, w028466]
        rw [if_pos (show (J : ℕ) = j from rfl)]
      · have w028466 : i ≠ J := fun h => hi (congrArg Fin.val h)
        simp [hi, w028466] }

theorem w366683 {w : w178017 L} {G : w865716 (w.v072991 1) w.w809109} {c : ℕ} {sc : w816080} {g : w566519} {p₀ : v921748 L}
    {w501155 : ℕ → (L ≃ₐ[ℚ] L)} (hF : w947575 w G c sc g p₀ w501155) (j : ℕ) (hj : j < G.N) :
    w947575 w (w931078 G j hj) c sc g p₀ w501155 :=
  ⟨hF.w654594, hF.w003953, hF.w727326, hF.w993878, hF.card_le, hF.w990192, hF.w432583, hF.w059889, hF.w627466, hF.size_le⟩

theorem w764699 {c₀ : ℕ} {w : w178017 L} {cp : v916385 w.toExt} {p₀ : v921748 L} {S : w379801 w.tov166225 cp p₀}
    (hR : w810210 c₀ w S) {sc : w816080} {g : w566519} {w501155 : ℕ → (L ≃ₐ[ℚ] L)} {G : w865716 (w.v072991 1) w.w809109} {m : ℕ}
    {C : w944255 g m G.n w501155 (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T))} (hF : w947575 w G c₀ sc g p₀ w501155) (hm : m ≤ sc.n)
    {k : ℕ} (hk : k < G.n) :
    (∀ x x' : w.W.M.F, w.w937997 sc (w101480 G C k) (G.w356836 G.w641148 k (w.w623945 1 (G.X k))) x →
        w.w937997 sc (w101480 G C k) (G.w356836 G.w641148 k (G.w641148 k)) x' →
        dist (S.v885041 (g.β.toNNReal • x')) (S.v885041 (g.β.toNNReal • x)) ≤ g.β / sc.T) ∧
      ∀ c' : ℤ, (c' = 0 ∨ c' = 1) → ∀ x x' : w.W.M.F,
        w.w937997 sc (w101480 G C k) (G.w356836 (w087194 w G c' G.R) k (w.w623945 1 (G.X k))) x →
        w.w937997 sc (w101480 G C k) (G.w356836 (w087194 w G c' G.R) k ((w087194 w G c' G.R) k)) x' →
        dist (S.v885041 (g.β.toNNReal • x')) (S.v885041 (g.β.toNNReal • x)) ≤ g.β / sc.T := by
  classical
  obtain ⟨w271445, hj0⟩ : ∃ j : Fin (G.n - k), (j : ℕ) = 0 := ⟨⟨0, by omega⟩, rfl⟩
  have hr : G.n - 1 - k < G.n := by omega
  have w240417 : G.n - G.w023968 k none = G.n - 1 - k + 1 := by simp only [w865716.w023968]; omega
  have w683407 : G.n - G.w023968 k (some (.inr w271445)) = G.n - 1 - k := by simp only [w865716.w023968, hj0]; omega
  have hP : ((p₀.1.P : ℕ) : ℝ) = ((G.q₀ : ℕ) : ℝ) := by rw [hF.w003953]
  have w790002 : ((p₀.1.P : ℕ) : ℝ) ≤ sc.T := by rw [hP]; exact hF.w993878
  have hcard : (Fintype.card w.D : ℝ) * Fintype.card (Option (Fin k ⊕ Fin (G.n - k))) ≤ sc.T := by
    rw [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      show k + (G.n - k) + 1 = G.n + 1 by omega]
    have h := hF.card_le
    have hd : (0 : ℝ) ≤ Fintype.card w.D := by positivity
    push_cast
    nlinarith
  have hw1 : ∀ i, C.l (G.n - 1 - k) ≤ i → i < C.l (G.n - 1 - k) + C.Lw (G.n - 1 - k) →
      (C.S (G.n - G.w023968 k none) (w501155 (G.n - 1 - k))).f i =
        (C.S (G.n - G.w023968 k (some (.inr w271445))) (w501155 (G.n - 1 - k))).f i + 1 := by
    intro i h1 h2
    rw [w240417, w683407, C.w239707 _ hr i, if_pos ⟨h1, h2⟩]
  have w503105 : ∀ i, (i < C.l (G.n - 1 - k) ∨ C.l (G.n - 1 - k) + C.Lw (G.n - 1 - k) ≤ i) →
      (C.S (G.n - G.w023968 k none) (w501155 (G.n - 1 - k))).f i =
        (C.S (G.n - G.w023968 k (some (.inr w271445))) (w501155 (G.n - 1 - k))).f i := by
    intro i h
    rw [w240417, w683407, C.w239707 _ hr i, if_neg (by omega), add_zero]
  have w054873 : Real.exp ((C.Lw (G.n - 1 - k) : ℝ) * g.η) ≤ ((p₀.1.P : ℕ) : ℝ) * (1 - 1 / sc.T) := by
    rw [hP]; exact C.w599225 _ hr
  have w222182 : ∀ τ', τ' ≠ w501155 (G.n - 1 - k) → ∀ i,
      (C.S (G.n - G.w023968 k none) τ').f i = (C.S (G.n - G.w023968 k (some (.inr w271445))) τ').f i := by
    intro τ' hτ' i
    rw [w240417, w683407, C.w875135 _ hr τ' hτ']
  have hf : ∀ (α : Option (Fin k ⊕ Fin (G.n - k)) × (L ≃ₐ[ℚ] L)) i,
      (C.S (G.n - G.w023968 k α.1) α.2).f i ≤ sc.n := fun _ _ => (C.w079639 _ _ _).trans hm
  have w886568 : p₀.1.ι (w501155 (G.n - 1 - k) • (0 : 𝓞 L)) = 0 := by rw [_root_.smul_zero, map_zero]
  have w966046 : ∀ Y : w131897 → 𝓞 L, v780494 (fun o => w.w623945 1 (G.X k) o ≠ w.w623945 1 (G.X k) o + (0 : 𝓞 L) * Y o) ≤
      sc.τ / 4 := by
    intro Y
    rw [w063112.w030168 fun o h => h (by simp)]
    linarith [sc.w282656]
  have w125642 : Loc (w.w623945 1 (G.X k)) :=
    (w667124.w044136 G hk).1.comp (fun t => w136914 (w.v072991 1) t.1)
  have w075152 := w667124.w044136 G hk
  have w867660 : p₀.1.ι (w501155 (G.n - 1 - k) • ((G.s : ℕ) : 𝓞 L)) = 0 := by
    have h1 : w501155 (G.n - 1 - k) • ((G.s : ℕ) : 𝓞 L) = ((G.s : ℕ) : 𝓞 L) :=
      map_natCast (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) (w501155 (G.n - 1 - k))) G.s
    rw [h1, map_natCast, CharP.cast_eq_zero_iff (w637941 p₀.1.P) (p₀.1.P : ℕ), hF.w003953]
    exact dvd_pow_self _ (by have := G.w473216; omega)
  refine ⟨fun x x' hx hx' => ?_, fun c' hc' x x' hx hx' => ?_⟩
  · have w313102 : ∀ v : w131897 → 𝓞 L,
        G.w356836 G.w641148 k v = fun α => α.elim v fun γ => w.w623945 1 (w667124.w038799 G k γ) := by
      intro v
      funext α
      rcases α with _ | a | j
      · rfl
      · exact (w667124.w935623 G hk (.inl a)).symm
      · exact (w667124.w935623 G hk (.inr j)).symm
    have w664436 : Loc (G.w641148 k) := by
      rw [← G.w058114 hk.le]
      exact (G.w792467 hk.le).1.comp (w136914 (w.v072991 1))
    have w581657 : v780494 (fun o => G.w641148 k o ≠ w.w623945 1 (G.X k) o +
        ((G.s : ℕ) : 𝓞 L) * w.w623945 1 (w667124.w038799 G k (.inr w271445)) o) ≤ sc.τ / 4 := by
      have e : w.w623945 1 (w667124.w038799 G k (.inr w271445)) = G.w641148 (k + 1) := by
        show (fun ω => w136914 (w.v072991 1) (w667124.w038799 G k (.inr w271445) ω)) = _
        rw [w667124.w935623 G hk]
        simp only [w667124.v498322, Sum.elim_inr, hj0, add_zero, w865716.w299127]
        rw [if_neg (by omega)]
      rw [e]
      exact (G.w622658 hk).trans (w110837.w076544 hF)
    rw [w313102] at hx hx'
    rw [dist_comm]
    exact hR sc g hF.w654594 w790002 (Fin k) (Fin (G.n - k)) w271445 hcard (w501155 (G.n - 1 - k))
      (fun i => C.S (G.n - G.w023968 k i.1) i.2) (fun _ _ => C.w514851 _ _ _) hf
      (C.l (G.n - 1 - k)) (C.Lw (G.n - 1 - k)) hw1 w503105 w054873 w222182
      (G.w990750 k) (w667124.w502714 G k) (w667124.w884313 G k) (G.X k) (w667124.low G k) (w667124.high G k)
      (w110837.w419514 hF k) (w110837.w552839 hF k) w075152
      (w667124.w456020 G k) (w667124.w038799 G k) (w667124.w773167 G hk) (w667124.w485774 G hk)
      (w667124.w772145 G hk) (fun γ => ⟨w110837.w861353 hF hk γ, w110837.w773815 hF hk γ⟩)
      (fun P hP => w110837.w938803 hF hk hP) (w110837.w981308 hF hk w271445 hj0) (w110837.w608596 hF k)
      0 ((G.s : ℕ) : 𝓞 L) w886568 w867660 (w110837.w104963 hF) (w110837.w301718 hF hk)
      (w.w623945 1 (G.X k)) (G.w641148 k) w125642 w664436 (w966046 _) w581657 x x' hx hx'
  · have vS : ∀ v : w131897 → 𝓞 L, G.w356836 (w087194 w G c' G.R) k v =
        fun α => α.elim v fun γ => w.w623945 1 (w667124.w947571 G c' k γ) := by
      intro v
      funext α
      rcases α with _ | a | j
      · rfl
      · exact (w667124.w920887 G hc' hk (.inl a)).symm
      · exact (w667124.w920887 G hc' hk (.inr j)).symm
    have w459056 : w087194 w G c' G.R k = G.small (G.w603930 c') k := by
      simp only [w087194, if_neg (show k ≠ G.n by omega)]
      rfl
    have w791543 : Loc (G.small (G.w603930 c') k) := by
      rw [← G.w554645 hc' hk]
      exact (G.w125368 hc' hk).1.comp (w136914 (w.v072991 1))
    have w953960 : p₀.1.ι (w501155 (G.n - 1 - k) •
        (if k + 1 < G.n then G.π k else G.π k * (c' : 𝓞 L))) = 0 := by
      split_ifs
      · exact hF.w727326 k hk
      · rw [smul_mul', map_mul, hF.w727326 k hk, zero_mul]
    have w590464 : v780494 (fun o => G.small (G.w603930 c') k o ≠ w.w623945 1 (G.X k) o +
        (if k + 1 < G.n then G.π k else G.π k * (c' : 𝓞 L)) * w.w623945 1 (w667124.w947571 G c' k (.inr w271445)) o) ≤
        sc.τ / 4 := by
      have e : w.w623945 1 (w667124.w947571 G c' k (.inr w271445)) = G.w143513 c' k (k + 1) := by
        show (fun ω => w136914 (w.v072991 1) (w667124.w947571 G c' k (.inr w271445) ω)) = _
        rw [w667124.w920887 G hc' hk]
        simp only [w667124.v498322, Sum.elim_inr, hj0, add_zero]
      rw [e]
      refine le_trans (v724198.w344807 fun o h => ?_) ((G.w518655 hc' hk).trans (w110837.w740550 hF))
      by_cases h1 : k + 1 < G.n
      · simp only [w865716.w143513, if_neg (show ¬ k + 1 < k by omega), if_neg (show k + 1 ≠ G.n by omega),
          if_pos h1] at h
        exact h
      · have h2 : k + 1 = G.n := by omega
        simp only [w865716.w143513,  if_neg (show ¬ k + 1 < k by omega), if_pos h2, if_neg h1] at h
        have e2 : G.small (G.w603930 c') (k + 1) o = (c' : 𝓞 L) * w136914 (w.v072991 1) (G.R o) := by
          simp only [w865716.small, show G.n - (k + 1) = 0 by omega, w865716.w698976, w865716.w603930]
        rw [e2]
        intro h'
        apply h
        rw [h']
        ring
    rw [w459056] at hx'
    rw [vS] at hx hx'
    rw [dist_comm]
    exact hR sc g hF.w654594 w790002 (Fin k) (Fin (G.n - k)) w271445 hcard (w501155 (G.n - 1 - k))
      (fun i => C.S (G.n - G.w023968 k i.1) i.2) (fun _ _ => C.w514851 _ _ _) hf
      (C.l (G.n - 1 - k)) (C.Lw (G.n - 1 - k)) hw1 w503105 w054873 w222182
      (G.w990750 k) (w667124.w502714 G k) (w667124.w884313 G k) (G.X k) (w667124.low G k) (w667124.high G k)
      (w110837.w419514 hF k) (w110837.w552839 hF k) w075152
      (w667124.w786284 G k) (w667124.w947571 G c' k) (w667124.w191441 G hc' hk)
      (w667124.w999977 G c' hk) (w667124.w449903 G c' hk)
      (fun γ => ⟨w110837.w957744 hF hk γ, w110837.w319517 hF hk γ⟩)
      (fun P hP => w110837.w747540 hF hc' hk hP) (w110837.w497764 hF hk w271445 hj0) (w110837.w608596 hF k)
      0 (if k + 1 < G.n then G.π k else G.π k * (c' : 𝓞 L)) w886568 w953960 (w110837.w104963 hF)
      (w110837.w510829 hF hk hc')
      (w.w623945 1 (G.X k)) (G.small (G.w603930 c') k) w125642 w791543 (w966046 _) w590464 x x' hx hx'

theorem w644031 (c₀ : ℕ) : ∃ c : ℕ, ∀ (w : w178017 L) (cp : v916385 w.toExt) (p₀ : v921748 L)
    (S : w379801 w.tov166225 cp p₀) (sc : w816080) (g : w566519) (w501155 : ℕ → (L ≃ₐ[ℚ] L)) (G : w865716 (w.v072991 1) w.w809109) (m : ℕ)
    (C : w944255 g m G.n w501155 (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T))) (w229224 : ℕ) (B : ℝ) (ℛ : v476373 w sc w229224 B),
    1 ≤ m → m ≤ sc.n → w810210 c₀ w S → w947575 w G c (w816080.depth sc m) g p₀ w501155 →
    (∀ r ≤ G.n, w733139 w sc w229224 B m (C.w740982 r)) →
    (∀ k < G.n, w668408 w sc m (G.w990750 k) ∧ w668408 w sc m (G.M k)) → ∀ k < G.n,
      (∀ x x' : w.W.M.F, w.w937997 (w816080.depth sc m) (w101480 G C k) (G.w356836 G.w641148 k (w.w623945 1 (G.X k))) x →
        w.w937997 (w816080.depth sc m) (w101480 G C k) (G.w356836 G.w641148 k (G.w641148 k)) x' →
        dist (S.v885041 (g.β.toNNReal • x')) (S.v885041 (g.β.toNNReal • x)) ≤ g.β / sc.T) ∧
      ∀ w829812 : w131897 → w778835 w.D (((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R' : ℕ)), (w829812 = G.R ∨ ∃ j < G.N, w829812 = G.w007812 j) →
      ∀ c' : ℤ, (c' = 0 ∨ c' = 1) →
        ∀ x x' : w.W.M.F, w.w937997 (w816080.depth sc m) (w101480 G C k) (G.w356836 (w087194 w G c' w829812) k (w.w623945 1 (G.X k))) x →
        w.w937997 (w816080.depth sc m) (w101480 G C k) (G.w356836 (w087194 w G c' w829812) k ((w087194 w G c' w829812) k)) x' →
        dist (S.v885041 (g.β.toNNReal • x')) (S.v885041 (g.β.toNNReal • x)) ≤ g.β / sc.T := by
  refine ⟨c₀, fun w cp p₀ S sc g w501155 G m C w229224 B ℛ hm1 hmn hR hF _ _ k hk => ?_⟩
  have hdn : m ≤ (w816080.depth sc m).n := by
    show m ≤ max 1 (min m sc.n)
    omega
  refine ⟨(w764699 hR (sc := w816080.depth sc m) (C := C) hF hdn hk).1, fun w829812 w666257 c' hc' x x' hx hx' => ?_⟩
  rcases w666257 with rfl | ⟨j, hj, rfl⟩
  · exact (w764699 hR (sc := w816080.depth sc m) (C := C) hF hdn hk).2 c' hc' x x' hx hx'
  · have w790517 : ∀ α, (w931078 G j hj).w023968 k α = G.w023968 k α := by
      intro α; rcases α with _ | a | b <;> rfl
    have e1 : w101480 (w931078 G j hj) C k = w101480 G C k := by
      funext i
      obtain ⟨α, τ⟩ := i
      first
        | (rcases α with _ | a | b <;> rfl)
        | (show C.w740982 ((w931078 G j hj).n - (w931078 G j hj).w023968 k α) τ = C.w740982 (G.n - G.w023968 k α) τ
           rw [w790517]; rfl)
    have w459056 : ∀ t i, (w931078 G j hj).w698976 t i = G.w698976 t i := by
      intro t i
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [w865716.w698976, w865716.w698976, ih]; rfl
    have e2 : w087194 w (w931078 G j hj) c' (w931078 G j hj).R = w087194 w G c' (G.w007812 j) := by
      funext i
      show (if i = G.n then w.w623945 1 (G.w007812 j) else (w931078 G j hj).w698976 (w625435 w c' (G.w007812 j)) (G.n - i)) =
        (if i = G.n then w.w623945 1 (G.w007812 j) else G.w698976 (w625435 w c' (G.w007812 j)) (G.n - i))
      rw [w459056]
    have w694113 : (w931078 G j hj).X k = G.X k := rfl
    have w033666 : ∀ v x, (w931078 G j hj).w356836 v k x = G.w356836 v k x := by
      intro v x; funext α; rcases α with _ | a | b <;> rfl
    have h := (w764699 hR (sc := w816080.depth sc m) (G := w931078 G j hj) (C := C) (w366683 hF j hj) hdn hk).2 c' hc'
    rw [← e2, ← w694113, ← w033666, ← e1] at hx
    rw [← e2, ← w033666, ← e1] at hx'
    exact h x x' hx hx'

end w920300.v705012.w552089
