module

public import P.M91226
public import P.M75583
public import P.M01095
public import P.M43750
public import P.M19182
public import P.M00621
public import P.M62551

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace w920300.v705012.w878412
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w920300.v705012 w920300.v705012.w552089

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w612004 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {σ : Type} {s : Finset σ} {u v : σ → X}
    (h : ∀ i ∈ s, u i = v i) : w381257 s u = w381257 s v := by
  unfold w381257
  rw [List.map_congr_left fun j hj => h j (Finset.mem_toList.mp hj)]

theorem w368965 {w : w178017 L} {σ : Type} (s : Finset σ) (u : σ → w.W.M.F)
    (hu : ∀ i ∈ s, (u i).v463997 = 0) : (w381257 s u).v463997 = 0 := by
  unfold w381257
  have key : ∀ l : List σ, (∀ i ∈ l, (u i).v463997 = 0) → ((l.map u).foldr (· ⊞₂ ·) 0).v463997 = 0 := by
    intro l hl
    induction l with
    | nil =>
      show (0 : w.W.M.F).v463997 = 0
      rw [← w903466.v720974 (0 : w.W.M.F), w560912.w064075]
      simp
    | cons a l ih =>
      simp only [List.map_cons, List.foldr_cons]
      rw [w560912.w115079, hl a List.mem_cons_self, ih fun i hi => hl i (List.mem_cons_of_mem _ hi), add_zero]
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem w023810 {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {K : Set X} (hK : w062227 K)
    (n : ℕ) (u : ℕ → X) (hu : ∀ j < n, u j ∈ K) :
    (w381257 Finset.univ fun i : Fin n => u i) = w381257 (Finset.range n) u := by
  classical
  let v : ℕ → X := fun j => if j < n then u j else 0
  have w573381 : ∀ j, v j ∈ K := fun j => by
    by_cases h : j < n
    · simp only [v, if_pos h]; exact hu j h
    · simp only [v, if_neg h]; exact hK.zero
  have h1 : (w381257 Finset.univ fun i : Fin n => u i) = w381257 Finset.univ fun i : Fin n => v (Fin.val i) :=
    w612004 fun i _ => by simp only [v, if_pos i.2]
  have h2 := w883580.w870219 hK v w573381 (Fin.val : Fin n → ℕ) (Finset.univ : Finset (Fin n))
    fun i _ j _ h => Fin.ext h
  have h3 : (Finset.univ : Finset (Fin n)).image Fin.val = Finset.range n := by
    ext j
    constructor
    · intro h
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
      exact Finset.mem_range.2 i.2
    · intro h
      exact Finset.mem_image.2 ⟨⟨j, Finset.mem_range.1 h⟩, Finset.mem_univ _, rfl⟩
  rw [h1, h2, h3]
  exact w612004 fun j hj => by simp only [v, if_pos (Finset.mem_range.1 hj)]

end w920300.v705012.w878412

namespace w920300.v705012.w552089
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w920300.v705012 w920300.v705012.w878412

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w101239 (c : ℕ) (w : w178017 L) (cp : v916385 w.toExt) (p₀ : v921748 L)
    (S : w379801 w.tov166225 cp p₀) (sc : w816080) (g : w566519) (w501155 : ℕ → (L ≃ₐ[ℚ] L)) (G : w865716 (w.v072991 1) w.w809109) (m : ℕ)
    (C : w944255 g m G.n w501155 (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T))) (w229224 : ℕ) (B : ℝ) (ℛ : v476373 w sc w229224 B) :
    1 ≤ m → m ≤ sc.n → w947575 w G c (w816080.depth sc m) g p₀ w501155 → (∀ r ≤ G.n, w733139 w sc w229224 B m (C.w740982 r)) →
    (∀ k < G.n, w668408 w sc m (G.w990750 k) ∧ w668408 w sc m (G.M k)) → 0 < G.n →
    ∀ w829812 : w131897 → w778835 w.D (((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R' : ℕ)), (w829812 = G.R ∨ ∃ j < G.N, w829812 = G.w007812 j) →
    ∀ γ γ₀ : w328301, (∀ k < G.n, w205776 γ (G.X k) = w.w425505 1 (G.X k) fun o => G.v911147 k * w.w623945 1 w829812 o) →
    (∀ k < G.n, v780494 (fun o => w.w623945 1 (w205776 γ₀ (w.w425505 1 (G.X k) fun o => G.v911147 k * w.w623945 1 w829812 o)) o ≠
      G.small (w.w623945 1 w829812) k o) ≤ 2 * (G.n : ℝ) * (Fintype.card w.D : ℝ) / (G.u : ℝ)) →
      dist (S.v885041 (g.β.toNNReal • w381257 (Finset.range G.n) fun j =>
          ℛ.w293067 (C.w740982 (G.n - j)) (G.w990750 j) (w205776 γ₀ (w205776 γ (G.X j)))))
        (S.v885041 (g.β.toNNReal • w420236 ℛ G C.w740982 G.w990750 (G.small (w625435 w 1 w829812)) 0)) ≤ g.β * (20 * sc.e) := by
  classical
  intro hm1 hmn hF hT hA hnpos w829812 w666257 γ γ₀ hγ w730233
  have w553500 : ∀ k : Fin G.n, w733139 w sc w229224 B m (C.w740982 (G.n - k)) := fun k => hT _ (Nat.sub_le _ _)
  have w057948 : ∀ k : Fin G.n, w668408 w sc m (G.w990750 k) := fun k => (hA k k.2).1
  have w110546 : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by exact_mod_cast w.v304463
  have hcard : (Fintype.card (Fin G.n) : ℝ) ≤ sc.T := by
    rw [Fintype.card_fin]
    have h := hF.card_le
    have hT' : (w816080.depth sc m).T = sc.T := rfl
    rw [hT'] at h
    have w143865 : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
    nlinarith
  have w404303 : w369767 fun o (k : Fin G.n) => G.X k o := by
    have h0 := G.w405995.comp (w904530 (AddMonoidHom.fst _ _) Prod.fst_surjective)
    exact h0
  have w721042 : w369767 fun o (k : Fin G.n) => w205776 γ₀ (w205776 γ (G.X k)) o := (w404303.w205776 γ).w205776 γ₀
  have w315701 : w369767 fun o (k : Fin G.n) => w909024 (w.v072991 1) (G.w990750 k) (G.small (w625435 w 1 w829812) k o) :=
    w301637 w G w829812 w666257 1
  obtain ⟨hu1, hI1⟩ := (w834876 (E := fun k : Fin G.n => w205776 γ₀ (w205776 γ (G.X k)))).1 w721042
  obtain ⟨hu2, hI2⟩ := (w834876
    (E := fun (k : Fin G.n) o => w909024 (w.v072991 1) (G.w990750 k) (G.small (w625435 w 1 w829812) k o))).1 w315701
  have w932147 := ℛ.w973593 m (fun k : Fin G.n => C.w740982 (G.n - k)) (fun k => G.w990750 k)
    (fun k => w205776 γ₀ (w205776 γ (G.X k))) (fun _ => 1) hcard w553500 w057948 hu1 (fun _ => le_rfl)
  have w707494 := ℛ.w973593 m (fun k : Fin G.n => C.w740982 (G.n - k)) (fun k => G.w990750 k)
    (fun (k : Fin G.n) o => w909024 (w.v072991 1) (G.w990750 k) (G.small (w625435 w 1 w829812) k o)) (fun _ => 1) hcard w553500 w057948 hu2
    (fun _ => le_rfl)
  have hω : w.w231743 sc.ω := hF.w654594.2.2.1.2.1
  have w916902 : (1 : ℝ) ≤ w.w809109 := w110546.trans w.w284840
  have hc : w.w809109 ≤ sc.T := by
    have w754179 : w.w809109 ^ 10 ≤ sc.T := hF.w654594.2.2.2
    have : w.w809109 ≤ w.w809109 ^ 10 := le_self_pow₀ w916902 (by norm_num)
    linarith
  have htop : w625435 w 1 w829812 = w.w623945 1 w829812 := by
    funext o
    show ((1 : ℤ) : 𝓞 L) * _ = _
    rw [Int.cast_one, one_mul]
  have hu : (0 : ℝ) < G.u := by exact_mod_cast pow_pos G.q₀.2.pos G.e
  have w528567 : ∀ α : Fin G.n, v780494 (fun o => w.w623945 1 (w205776 γ₀ (w205776 γ (G.X α))) o ≠
      w.w623945 1 (fun o => w909024 (w.v072991 1) (G.w990750 α) (G.small (w625435 w 1 w829812) α o)) o) ≤ (w816080.depth sc m).τ / 2 := by
    intro α
    have hiv : w.w623945 1 (fun o => w909024 (w.v072991 1) (G.w990750 α) (G.small (w625435 w 1 w829812) α o)) =
        G.small (w.w623945 1 w829812) α := by
      funext o
      show w136914 (w.v072991 1) (w909024 (w.v072991 1) (G.w990750 α) (G.small (w625435 w 1 w829812) α o)) = _
      rw [htop, w865716.w603657.v707503 G _ α.2 o, w147857 (w.v072991 1)]
    show v780494 (fun o => w.w623945 1 (w205776 γ₀ (w205776 γ (G.X α))) o ≠
      w.w623945 1 (fun o => w909024 (w.v072991 1) (G.w990750 α) (G.small (w625435 w 1 w829812) α o)) o) ≤ sc.τ / 2
    rw [hγ α α.2, hiv]
    refine (w730233 α α.2).trans ?_
    have w078937 : 8 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) ≤ sc.τ * G.u := (div_le_iff₀ hu).1 hF.w432583
    rw [div_le_iff₀ hu]
    have w143865 : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
    nlinarith [mul_nonneg w143865 (le_trans zero_le_one w110546)]
  have w059889 : ∀ P ∈ (w816080.depth sc m).ω.S, ∃ E : Fin G.n × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ (w816080.depth sc m).n),
      w.w356504 P (w816080.depth sc m).n ((w816080.depth sc m).τ / 4) E fun α => w.w623945 1 (w205776 γ₀ (w205776 γ (G.X α))) := by
    intro P hP
    have w572634 : P ∈ w.w467740 := hω hP
    have hQR : (0 : ℝ) < (G.w005243 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne G.w005243)
    have w481077 : (G.w005243 : ℝ) ≤ (G.B₀ : ℝ) := by
      have hB := G.w761746
      have h4 : (1 : ℝ) ≤ w.w809109 ^ 4 * G.w212115 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ w916902) G.w992280
      have hS : (((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R' : ℕ) : ℝ) = (G.w005243 : ℝ) := rfl
      rw [hS] at hB
      nlinarith
    have hh := hF.w059889 P hP
    have w773064 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ (w816080.depth sc m).n := by positivity
    have hX : (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ (w816080.depth sc m).n / (G.w005243 : ℝ) ≤ sc.τ / 32 := by
      have e1 : 4 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ (w816080.depth sc m).n / (G.w005243 : ℝ) =
          4 * ((G.n : ℝ) + 1) * ((Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ (w816080.depth sc m).n / (G.w005243 : ℝ)) := by
        ring
      rw [e1] at hh
      have hx0 : 0 ≤ (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ (w816080.depth sc m).n / (G.w005243 : ℝ) := by positivity
      have w143865 : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
      have hτ' : (w816080.depth sc m).τ = sc.τ := rfl
      rw [hτ'] at hh
      nlinarith
    have w982678 : (P : ℕ) ^ (w816080.depth sc m).n ≤ G.B₀ := by
      have : ((P : ℕ) : ℝ) ^ (w816080.depth sc m).n ≤ (G.w005243 : ℝ) := by
        have h' : (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ (w816080.depth sc m).n ≤ sc.τ / 32 * G.w005243 :=
          (div_le_iff₀ hQR).1 hX
        have hτ1 : sc.τ ≤ 1 := by
          have hT : (0 : ℝ) < sc.T := by linarith [sc.w487912]
          have w251178 : sc.e / sc.T ≤ 1 := by
            rw [div_le_one hT]
            have : sc.e ≤ 1 / sc.T := sc.w174030
            have : 1 / sc.T ≤ 1 := by rw [div_le_one hT]; linarith [sc.w487912]
            linarith [sc.w487912]
          exact sc.w840497.trans (pow_le_one₀ (div_nonneg sc.w126749.le hT.le) w251178)
        nlinarith
      exact_mod_cast this.trans w481077
    have hBN : ∀ α : Fin G.n, G.B₀ ≤ G.w990750 α := fun α => Nat.le_mul_of_pos_left _ (pow_pos G.q₀.2.pos _)
    obtain ⟨E, hE⟩ := w.w715382 w572634 (w816080.depth sc m).n (q := fun α : Fin G.n => G.w990750 α) G.B₀ w982678 hBN
      (fun α => w205776 γ₀ (w205776 γ (G.X α))) w721042
    have w032394 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ (w816080.depth sc m).n : ℕ) : ℝ) / (G.B₀ : ℝ) ≤
        (w816080.depth sc m).τ / 4 := by
      push_cast
      have hB0 : (0 : ℝ) < G.B₀ := hQR.trans_le w481077
      calc (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ (w816080.depth sc m).n / (G.B₀ : ℝ)
          ≤ (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ (w816080.depth sc m).n / (G.w005243 : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hQR w481077
        _ ≤ sc.τ / 32 := hX
        _ ≤ sc.τ / 4 := by linarith [sc.w282656]
    exact ⟨E, hE.1, fun α τ' => (hE.2 α τ').trans w032394⟩
  have hdist := w883580.Field.v690086.w178017.w937997.v591684 w w932147 w707494 hω hc w528567 w059889
  ·
    haveI : w.W.IsDense := w.tov166225.toExt.w175832
    obtain ⟨K1, hK1, w632446, -⟩ := w525773 (W := w.W) hI1
      (x := fun k : Fin G.n => ℛ.w293067 (C.w740982 (G.n - k)) (G.w990750 k) (w205776 γ₀ (w205776 γ (G.X k))))
      fun k => ⟨ℛ.w252960 _ (w553500 k) (w057948 k) (hu1 k), ℛ.fix _ (w553500 k) (w057948 k) (hu1 k)⟩
    obtain ⟨K2, hK2, w145499, -⟩ := w525773 (W := w.W) hI2
      (x := fun k : Fin G.n => ℛ.w293067 (C.w740982 (G.n - k)) (G.w990750 k)
        fun o => w909024 (w.v072991 1) (G.w990750 k) (G.small (w625435 w 1 w829812) k o))
      fun k => ⟨ℛ.w252960 _ (w553500 k) (w057948 k) (hu2 k), ℛ.fix _ (w553500 k) (w057948 k) (hu2 k)⟩
    have hb1 : (w381257 Finset.univ fun k : Fin G.n =>
        ((fun _ => (1 : ℝ≥0)) k) • ℛ.w293067 (C.w740982 (G.n - k)) (G.w990750 k) (w205776 γ₀ (w205776 γ (G.X k)))) =
        w381257 (Finset.range G.n) fun j => ℛ.w293067 (C.w740982 (G.n - j)) (G.w990750 j) (w205776 γ₀ (w205776 γ (G.X j))) := by
      rw [w612004 fun k _ => one_smul ℝ≥0 _]
      exact w023810 hK1 G.n
        (fun j => ℛ.w293067 (C.w740982 (G.n - j)) (G.w990750 j) (w205776 γ₀ (w205776 γ (G.X j)))) fun j hj => w632446 ⟨j, hj⟩
    have hb2 : (w381257 Finset.univ fun k : Fin G.n =>
        ((fun _ => (1 : ℝ≥0)) k) • ℛ.w293067 (C.w740982 (G.n - k)) (G.w990750 k)
          fun o => w909024 (w.v072991 1) (G.w990750 k) (G.small (w625435 w 1 w829812) k o)) =
        w420236 ℛ G C.w740982 G.w990750 (G.small (w625435 w 1 w829812)) 0 := by
      rw [w612004 fun k _ => one_smul ℝ≥0 _, w384761]
      exact w023810 hK2 G.n
        (fun j => ℛ.w293067 (C.w740982 (G.n - j)) (G.w990750 j) fun o => w909024 (w.v072991 1) (G.w990750 j) (G.small (w625435 w 1 w829812) j o))
        fun j hj => w145499 ⟨j, hj⟩
    have hx := hdist
    rw [hb1, hb2] at hx
    have w992060 : (w381257 (Finset.range G.n) fun j =>
        ℛ.w293067 (C.w740982 (G.n - j)) (G.w990750 j) (w205776 γ₀ (w205776 γ (G.X j)))).v463997 = 0 :=
      w368965 _ _ fun j hj => (ℛ.w252960 _ (w553500 ⟨j, Finset.mem_range.1 hj⟩) (w057948 ⟨j, Finset.mem_range.1 hj⟩)
        (hu1 ⟨j, Finset.mem_range.1 hj⟩)).v463997
    have w043051 : (w420236 ℛ G C.w740982 G.w990750 (G.small (w625435 w 1 w829812)) 0).v463997 = 0 := by
      rw [w384761]
      exact w368965 _ _ fun j hj => (ℛ.w252960 _ (w553500 ⟨j, Finset.mem_range.1 hj⟩)
        (w057948 ⟨j, Finset.mem_range.1 hj⟩) (hu2 ⟨j, Finset.mem_range.1 hj⟩)).v463997
    have w829029 : ∀ y : w.W.M.F, y.v463997 = 0 → y.w219048 = y := fun y hy => by
      unfold w560912.w219048
      rw [hy, neg_zero, w560912.w352774]
    have w387345 : ∀ y : w.W.M.F, y.v463997 = 0 → (g.β.toNNReal • y).v463997 = 0 := fun y hy => by
      rw [w560912.w064075, hy, mul_zero]
    have hβ : (g.β.toNNReal : ℝ) = g.β := Real.coe_toNNReal _ g.w751549.le
    have h1 := (S.v485645.w453492 (g.β.toNNReal • w381257 (Finset.range G.n) fun j =>
        ℛ.w293067 (C.w740982 (G.n - j)) (G.w990750 j) (w205776 γ₀ (w205776 γ (G.X j))))
      (g.β.toNNReal • w420236 ℛ G C.w740982 G.w990750 (G.small (w625435 w 1 w829812)) 0)).1
    rw [w829029 _ (w387345 _ w992060), w829029 _ (w387345 _ w043051), w903466.v039638, hβ] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hx g.w751549.le)

end w920300.v705012.w552089
