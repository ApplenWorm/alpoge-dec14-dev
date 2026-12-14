module

public import P.M20223
public import P.M71440
public import P.M92805
public import P.M06661
public import P.M55327
public import P.M04769
public import P.M42529
public import P.M94518
public import P.M09493
public import P.M76418
public import P.M05954
public import P.M13078
public import P.M57399
public import P.M18009
public import P.M67785
public import P.M23067
import P.M25890

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w134335

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498 w920300.v599355

open Classical

theorem w666286 (hH : w416668) : ∃ w269188 : ℕ, ∀ w176945 : ℝ, 0 < w176945 → ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, w269188 ≤ ce →
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : w178017) (sc : w816080) (h η : ℝ) (n m : ℕ) (σ₁ σ₀ : Type) [Fintype σ₁] [DecidableEq σ₁]
      [Nonempty σ₁] [Fintype σ₀] [DecidableEq σ₀] (g : σ₁ ⊕ σ₀ → ℤ → ℕ) (side N : ℕ) (D o ε U δ : ℝ),
    w665743.w864537 ce c B x sc h → sc.n = n → v274379 c Θ sc h η (Fintype.card (σ₁ ⊕ σ₀)) →
    c * Real.log (h * sc.T) ≤ n → m ≤ n → w875043 η g → (∀ α k, g α k ≤ m) →
    (Fintype.card (σ₁ ⊕ σ₀) : ℝ) ≤ w176945 * Fintype.card σ₁ →
    Θ ^ 25 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) → side * Real.log 2 ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ 2 ^ side → η ≤ (side * Real.log 2) ^ (-3 : ℝ) →
    0 ≤ D → N * D ≤ h * sc.T / 2 → 0 ≤ ε → ε ≤ 1 / 4 → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ →
    sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ s : v568754 w sc h η (fun α => w189047.w225257 (g α)) (fun _ => 2 ^ side) D (Θ ^ 2)
        (o + sc.T ^ (-(19 / 20 : ℝ))) (2 * ε + w648824.v670591 sc 5),
    w648824.w974681 sc (fun α => (w189047.w225257 (g α)).w321324 h η) s.y (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T)
      (2 * δ + w648824.v670591 sc 5) →
    Nonempty (w908784 w sc h η (σ₁ × Fin N) (fun α => g (Sum.inl α.1)) (2 ^ side)
      (N * D - N * h * (∑ i : σ₀, w189047.wt (w189047.w225257 (g (Sum.inr i))) η m 0 (w355499 η)) * (side * Real.log 2) +
        C * h * Fintype.card (σ₁ ⊕ σ₀) * N * (n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1))
      (Θ ^ C * N) (Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ))) (C * ε + w648824.v670591 sc 9) (3 * sc.n * Real.log sc.Y)
      (U - side * Real.log 2 - c₀ * Real.log sc.T) (C * δ + w648824.v670591 sc 9)) := by
  obtain ⟨c₀, w054985⟩ := v468098.w833195 hH
  obtain ⟨w390472, w907243⟩ := w046837.w821168 c₀
  obtain ⟨w524458, w812727⟩ := w046837.w045752 hH c₀
  obtain ⟨w561660, w906346⟩ := w202097.w515116 hH
  obtain ⟨w425516, w194011⟩ := w202097.w803869 c₀
  refine ⟨w390472 + w524458 + w561660 + w425516, fun w176945 hKc => ?_⟩
  obtain ⟨C, w821773, w076243⟩ := w194011 w176945 hKc
  refine ⟨C, w821773, fun ce hce => ?_⟩
  obtain ⟨c₁, hR⟩ := w907243 ce (by omega)
  obtain ⟨c₂, w513829⟩ := w812727 ce (by omega)
  obtain ⟨c₃, w222260⟩ := w906346 ce (by omega)
  obtain ⟨c₄, hN⟩ := w076243 ce (by omega)
  refine ⟨c₁ + c₂ + c₃ + c₄ + 20, fun c hc => ?_⟩
  intro Θ B x w sc h η n m σ₁ σ₀ _ _ _ _ _ g side N D o ε U δ hS hn w878374 w005232 hm w685318 hg hK hN1 hN2 hz hq hη
    hD w393929 hε0 w316566 w116903 w122121 hδ w721042 w315701 s w831980
  haveI : Nonempty (σ₁ ⊕ σ₀) := ⟨Sum.inl (Classical.arbitrary σ₁)⟩
  have hh : 0 < h := lt_of_lt_of_le (by have := sc.w487912; positivity) hS.w712866
  have w458178 : 0 < η := w878374.w910063
  have w018422 : η ≤ 1 / 50 := w878374.w536597.trans (by norm_num)
  have hβ : (w763012.w827927 hh w458178 w018422 0 (w355499 η)).β = h := by simp [w763012.w827927]
  have hP : ∀ α, (w189047.w225257 (g α)).v364617 m 0 (w355499 η) := fun α =>
    w202097.w726423 w458178 (hg α) (fun k hk => w685318 α k hk)
  have w997774 : w046837.w362625 ce c Θ B x sc h η n m (σ₁ ⊕ σ₀) (Fintype.card (σ₁ ⊕ σ₀)) N side
      (fun α => w189047.w225257 (g α)) (fun _ => side) U :=
    ⟨hS, hn, w878374, inferInstance, by linarith [w878374.names, w878374.ge], hN1, hN2, by exact_mod_cast hm, hP,
      fun _ => le_rfl, fun _ => hq, hz, hη, w005232, w721042⟩
  obtain ⟨w889606, w160648, ⟨Ω, w760459⟩, w758234⟩ := hR c (by omega) Θ B x w sc h η n m (σ₁ ⊕ σ₀)
    (Fintype.card (σ₁ ⊕ σ₀)) N side (fun α => w189047.w225257 (g α)) (fun _ => side) U hh w458178 w018422 w997774
  obtain ⟨w632629, hM1, hM2, hM3, w886819, w142431, h5, w857197, w521530⟩ := w513829 c (by omega) Θ B x w sc h η n m
    (σ₁ ⊕ σ₀) (Fintype.card (σ₁ ⊕ σ₀)) N side (fun α => w189047.w225257 (g α)) (fun _ => side) U w997774
  obtain ⟨⟨w286784, w895294, w412683, w216636, w350595, w030503⟩, ⟨w261273, w200324, w958203, w114691, w326166, w103330, w186249, w266164⟩, w074350, w809400, w888237, w539055, w892391, w533896, w211120,
    w002111, w282909, w829801, w861260⟩ := hN c (by omega) Θ B x sc h η n m σ₁ σ₀ g side N D o ε U δ hS hn w878374 w005232 hm w685318 hg
    hK hN1 hN2 hz hq hη hD w393929 hε0 w316566 w116903 w122121 hδ w721042 w315701
  obtain ⟨y, hyR, w492350, hyA⟩ := w222260 c (by omega) Θ B x w sc h η n m (σ₁ ⊕ σ₀) (Fintype.card (σ₁ ⊕ σ₀)) N side
    (fun α => w189047.w225257 (g α)) U w997774 hD w030503 (by positivity) le_rfl w286784 w895294 w412683 w216636 w350595 w315701 s w831980
  let J : ∀ α : σ₁ ⊕ σ₀, w.w514595 sc (2 ^ side) ((w189047.w225257 (g α)).w321324 h η) := fun α => (w632629 α).some
  let w801339 : σ₁ ⊕ σ₀ → ℕ := fun _ => 2 ^ (side + 2 * sc.n)
  have w844882 : ∀ α, (((fun _ : σ₁ ⊕ σ₀ => 2 ^ side) α : ℕ) : ℝ) *
      ((w763012.w827927 hh w458178 w018422 0 (w355499 η)).β * sc.T) ^ c₀ ≤ w801339 α := by
    intro α
    rw [hβ]
    exact hM1 α
  have w589236 : ∀ α (Q : ℕ) [NeZero Q], w801339 α ≤ Q → Q ≤ w801339 α * (fun _ : σ₁ ⊕ σ₀ => 2 ^ side) α →
      Nonempty (w.w514595 sc Q ((w189047.w225257 (g α)).w321324 h η)) := fun α Q _ h1 h2 => hM3 α Q h1 h2
  let q' : σ₀ → ℕ := fun _ => 2 ^ (5 * sc.n)
  have w693152 : ∀ i, (5 : ℝ) ^ sc.n * sc.T ^ c₀ ≤ q' i := by
    intro i
    push_cast [q']
    exact h5
  have w423161 : ∀ i, (q' i : ℝ) * ((w763012.w827927 hh w458178 w018422 0 (w355499 η)).β * sc.T) ^ (2 * c₀) ≤
      (((fun _ : σ₁ ⊕ σ₀ => 2 ^ side) (Sum.inr i) : ℕ) : ℝ) := by
    intro i
    rw [hβ]
    push_cast [q']
    exact w857197 (Sum.inr i)
  let ζ' : ∀ i, w551197 w sc (q' i) ((w189047.w225257 (g (Sum.inr i))).w321324 h η) := fun i =>
    (w521530 (Sum.inr i)).choose
  have hζ' : ∀ i (X : w131897 → ZMod (q' i)), w369767 X →
      |w225675 ((ζ' i).Y X) ^ 2 - w081091 sc.n ((w189047.w225257 (g (Sum.inr i))).w321324 h η)
        ((w189047.w225257 (g (Sum.inr i))).w321324 h η)| ≤ 1 / sc.T :=
    fun i X hX => (w521530 (Sum.inr i)).choose_spec.w803044 X hX
  have hy₀ : ∀ X : w131897 → ∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod ((fun _ : σ₁ ⊕ σ₀ => 2 ^ side) k.1), w369767 X →
      w.v090508 (y.Y X) (Θ ^ 5 * Real.sqrt N) (N * D + h)
          (Real.sqrt N * (o + sc.T ^ (-(19 / 20 : ℝ))) + 1 / sc.T) ∧
        dist (y.Y X) (w.w300709 N J fun k ω => X ω k) ≤
          (2 * ε + w648824.v670591 sc 5 + w648824.v670591 sc 6) * Real.sqrt ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) :=
    fun X hX => ⟨hyR X hX, w492350 J X hX⟩
  have hI : w595660 w.A := fun ℓ x x' hx hx' => w153343 w.exact ℓ hx hx'
  obtain ⟨w856897, w815254, y', -, hnr, w098450, -, hkp, -⟩ := w054985 w hI sc (w763012.w827927 hh w458178 w018422 0 (w355499 η))
    (2 * Θ) (side * Real.log 2) w160648 σ₁ σ₀ N (fun α => (w189047.w225257 (g α)).w321324 h η) (fun _ => 2 ^ side) Ω
    w760459 J w801339 w844882 hM2 w589236 q' w693152 w423161 ζ' hζ' y _ _ _ (2 * ε + w648824.v670591 sc 5 + w648824.v670591 sc 6) hy₀ w261273 w200324 w958203
    (by rw [hβ]; exact w114691) w326166 w103330 w186249 w266164 ((h * sc.T) ^ 2) sc.T (1 / sc.T) w758234 w074350 (by rw [hβ]; exact w809400)
    (by rw [hβ]; exact w888237)
  have w589096 : (20 : ℝ) ≤ ((c₁ + c₂ + c₃ + c₄ + 20 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 20 ≤ c₁ + c₂ + c₃ + c₄ + 20)
  have hUle : U - side * Real.log 2 - ((c₁ + c₂ + c₃ + c₄ + 20 : ℕ) : ℝ) * Real.log sc.T ≤
      U - 20 * Real.log sc.T := by
    have := mul_le_mul_of_nonneg_right w589096 w861260
    linarith
  have w138566 : w648824.w974681 sc (fun α : σ₁ × Fin N => (w189047.w225257 (g (Sum.inl α.1))).w321324 h η) y'
      (3 * sc.n * Real.log sc.Y) (U - side * Real.log 2 - ((c₁ + c₂ + c₃ + c₄ + 20 : ℕ) : ℝ) * Real.log sc.T)
      (C * δ + w648824.v670591 sc 9) := by
    intro Q _ hQ hQl J'
    have w686030 : ∀ j : σ₀, (((fun _ : σ₁ ⊕ σ₀ => 2 ^ side) (Sum.inr j) : ℕ) : ℝ) * sc.T ^ 10 ≤
        (((fun _ : σ₀ => 2 ^ (side + 2 * sc.n)) j : ℕ) : ℝ) := fun j => (w886819 (Sum.inr j)).1
    have w648076 : ∀ j : σ₀, 3 * sc.n * Real.log sc.Y ≤ Real.log (((fun _ : σ₀ => 2 ^ (side + 2 * sc.n)) j : ℕ) : ℝ) ∧
        Real.log (((fun _ : σ₀ => 2 ^ (side + 2 * sc.n)) j : ℕ) : ℝ) ≤ U - 20 * Real.log sc.T :=
      fun j => ⟨(w886819 (Sum.inr j)).2.1, w282909⟩
    let J₀ : ∀ j : σ₀, w.w514595 sc ((fun _ : σ₀ => 2 ^ (side + 2 * sc.n)) j)
        ((w189047.w225257 (g (Sum.inr j))).w321324 h η) := fun j =>
      (hM3 (Sum.inr j) (2 ^ (side + 2 * sc.n)) le_rfl (Nat.le_mul_of_pos_right _ (by positivity))).some
    have w319285 : ∀ k, 3 * sc.n * Real.log sc.Y ≤ Real.log (Q k) ∧ Real.log (Q k) ≤ U - 20 * Real.log sc.T :=
      fun k => ⟨(hQl k).1, (hQl k).2.trans hUle⟩
    have hk := w046837.w125834 (q := fun _ : σ₁ ⊕ σ₀ => 2 ^ side)
      (p := fun α => (w189047.w225257 (g α)).w321324 h η) y hyA w686030 w648076 J₀ hQ w319285 J'
    exact w879698 (hkp _ _ hk) w002111
  let w858500 : ∀ k : σ₁ × Fin N, w551197 w sc (2 ^ side) ((w189047.w225257 (g (Sum.inl k.1))).w321324 h η) := fun k =>
    (w648824.w985539 w889606 (w142431 (Sum.inl k.1)) (J (Sum.inl k.1))).choose
  have w375782 : ∀ k, (w858500 k).tow889322 = (J (Sum.inl k.1)).tow223076.tow889322 ∧ w648824.w464626 (w858500 k) := fun k =>
    (w648824.w985539 w889606 (w142431 (Sum.inl k.1)) (J (Sum.inl k.1))).choose_spec
  have hpi : (w889322.v361912 fun k : σ₁ × Fin N => (w858500 k).tow889322) =
      w889322.v361912 fun k : σ₁ × Fin N => (J (Sum.inl k.1)).tow223076.tow889322 := by
    congr 1
    funext k
    exact (w375782 k).1
  refine ⟨⟨⟨w858500, fun k => (w375782 k).2, y', w975957 w098450 w892391 (by rw [hβ]; exact w539055) w533896, ?_⟩, w138566⟩⟩
  intro X hX
  rw [hpi]
  exact (hnr X hX).trans w211120

end w920300.v599355.w134335
