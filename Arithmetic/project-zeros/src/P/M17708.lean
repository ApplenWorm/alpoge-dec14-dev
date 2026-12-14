module
public import P.M60441
public import P.M24467
public import P.M10520
public import P.M08298
public import P.M70864
public import P.M48550
public import P.M94857
public import P.M52599
public import P.M62551
public import P.M74183

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v359527.w664613.w950904

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

private theorem w366862 {w : w883580.w178017} {κ : ℕ} {K : Set w.A.M.F} (hK : w062227 K) (u : Fin κ → w.A.M.F)
    (hu : ∀ j, u j ∈ K) : w381257 Finset.univ u = w381257 Finset.univ fun φ : Unit × Fin κ => u φ.2 := by
  refine hK.w159539 (fun j _ => hu j) (fun φ _ => hu φ.2) fun z _ => ?_
  simp only [Fintype.sum_prod_type, Fintype.sum_unique] <;> rfl

private theorem w154409 {w : w883580.w178017} {κ m : ℕ} {K : Set w.A.M.F} (hK : w062227 K)
    (u : (Unit × Fin κ) × Fin (m + 1) → w.A.M.F) (hu : ∀ α, u α ∈ K) :
    w381257 Finset.univ u =
      w381257 Finset.univ fun j : Fin κ => w381257 Finset.univ fun β : Unit × Fin (m + 1) => u (((), j), β.2) := by
  refine hK.w159539 (fun α _ => hu α) (fun j _ => hK.w298875 fun β _ => hu _) fun z hz => ?_
  rw [Finset.sum_congr rfl fun j _ => hK.w667358 hz fun β _ => hu _]
  simp only [Fintype.sum_prod_type, Fintype.sum_unique] <;> rfl

theorem w955248 {w : w883580.w178017} {m κ q' N₁ : ℕ} [NeZero q'] [NeZero N₁]
    (ξ : w889322 w (Unit × Fin (m + 1) → ZMod q')) (ζ : Unit × Fin (m + 1) → w889322 w (ZMod N₁)) (c s : ℝ≥0) {δ : ℝ}
    (h : Le (w961946 (Q := fun _ : w920300.v193216.w049437 Unit κ m => q') (q := fun _ : w920300.v193216.w049437 Unit κ m => N₁))
      (v477383.v663963 (v173046.w919121 fun _ : (Unit × Fin κ) × Fin (m + 1) => q')
        (v477383.w546029 (v173046.w919121 fun _ : (Unit × Fin κ) × Fin (m + 1) => q'))
        (w889322.v361912 fun _ : Unit × Fin κ => ξ))
      (v477383.add (w889322.w780036 c) (w889322.smul s (w889322.v361912 fun α : w920300.v193216.w049437 Unit κ m => ζ ((), α.2)))) δ) :
    Le (fun (a : Fin κ → Unit × Fin (m + 1) → ZMod q') (d : Fin κ → Unit × Fin (m + 1) → ZMod N₁) j =>
        w961946 (a j) (d j))
      (w889322.v361912 fun _ : Fin κ => ξ)
      (w889322.v361912 fun _ : Fin κ => w889322.w883630 (w889322.v361912 fun _ : Unit × Fin (m + 1) => w889322.w780036 c)
        (w889322.smul s (w889322.v361912 ζ))) δ := by
  obtain ⟨-, h2⟩ := h
  have hbij : ∀ d : Fin κ → Unit × Fin (m + 1) → ZMod N₁,
      Function.Bijective fun a : Fin κ → Unit × Fin (m + 1) → ZMod q' => fun j => w961946 (a j) (d j) := by
    intro d
    refine ⟨fun a b hab => ?_, fun b => ⟨fun j β => b j β - ((d j β).val : ZMod q'), ?_⟩⟩
    · funext j β
      have := congrFun (congrFun hab j) β
      simpa [w961946] using this
    · funext j β
      simp [w961946]
  refine ⟨hbij, fun A X w611673 => ?_⟩
  beta_reduce
  obtain ⟨hA, hX, w333160⟩ := w250976.mp w611673
  have hM : w369767 (fun o j => w961946 (A o j) (X o j)) :=
    (Indep.w381272 hA w333160 fun d => Equiv.ofBijective _ (hbij d)).1
  let w316332 : ∀ R : Type, (Fin κ → Unit × Fin (m + 1) → R) ≃ ((Unit × Fin κ) × Fin (m + 1) → R) := fun R =>
    { toFun := fun a α => a α.1.2 ((), α.2), invFun := fun b j β => b (((), j), β.2),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  set A' : w131897 → (Unit × Fin κ) × Fin (m + 1) → ZMod q' := fun o α => A o α.1.2 ((), α.2) with hA'
  set X' : w131897 → (Unit × Fin κ) × Fin (m + 1) → ZMod N₁ := fun o α => X o α.1.2 ((), α.2) with hX'
  have hU' : w369767 (fun o => (A' o, X' o)) :=
    v477383.w723595 (v477383.w546029 ((w316332 _).prodCongr (w316332 _))) _ w611673
  have w244651 : w369767 X' := (w250976.mp hU').2.1
  have key := h2 A' X' hU'
  have w926895 : ∀ B : w131897 → Fin κ → Unit × Fin (m + 1) → ZMod q', w369767 B →
      (w889322.v361912 fun _ : Fin κ => ξ).Y B =
        (v477383.v663963 (v173046.w919121 fun _ : (Unit × Fin κ) × Fin (m + 1) => q')
          (v477383.w546029 (v173046.w919121 fun _ : (Unit × Fin κ) × Fin (m + 1) => q'))
          (w889322.v361912 fun _ : Unit × Fin κ => ξ)).Y (fun o α => B o α.1.2 ((), α.2)) := by
    intro B hB
    obtain ⟨hU, hI⟩ := (w834876 (E := fun j ω => B ω j)).mp hB
    obtain ⟨K, hK, hmem, -⟩ := w525773 hI (x := fun j => ξ.Y fun ω => B ω j)
      fun j => ⟨w755866 w.A.prod (ξ.mean _ (hU j)), ξ.fix _ (hU j)⟩
    exact w366862 hK _ hmem
  have E2 : (w889322.v361912 fun _ : Fin κ => w889322.w883630 (w889322.v361912 fun _ : Unit × Fin (m + 1) => w889322.w780036 c)
        (w889322.smul s (w889322.v361912 ζ))).Y X =
      (v477383.add (w889322.w780036 c) (w889322.smul s (w889322.v361912 fun α : w920300.v193216.w049437 Unit κ m => ζ ((), α.2)))).Y X' := by
    obtain ⟨hU', hI'⟩ := (w834876 (E := fun α ω => X' ω α)).mp w244651
    obtain ⟨w141772, w260200⟩ := (w834876 (E := fun j ω => X ω j)).mp hX
    have w707145 : w851296 w.A.tow058570 X' = w381257 Finset.univ fun α => w851296 w.A.tow058570 fun o => X' o α :=
      (w950493 w.A hI' hI'.1).symm
    obtain ⟨K₁, hK₁, hm₁, -⟩ := w525773 hI' (x := fun α => c • w851296 w.A.tow058570 fun o => X' o α)
      fun α => ⟨w755866 w.A.prod ((w889322.w780036 (w := w) c).mean _ (hU' α)), (w889322.w780036 (w := w) c).fix _ (hU' α)⟩
    obtain ⟨K₂, hK₂, hm₂, -⟩ := w525773 hI' (x := fun α => s • (ζ ((), α.2)).Y fun o => X' o α)
      fun α => ⟨w755866 w.A.prod ((w889322.smul s (ζ ((), α.2))).mean _ (hU' α)),
        (w889322.smul s (ζ ((), α.2))).fix _ (hU' α)⟩
    have hP : ∀ j, (w889322.v361912 fun _ : Unit × Fin (m + 1) => w889322.w780036 (w := w) c).Y (fun o => X o j) ∈
        w816920 w.A (fun o => X o j) :=
      fun j => ⟨(w889322.v361912 fun _ : Unit × Fin (m + 1) => w889322.w780036 (w := w) c).fix _ (w141772 j),
        (w889322.v361912 fun _ : Unit × Fin (m + 1) => w889322.w780036 (w := w) c).mean _ (w141772 j)⟩
    have hQ : ∀ j, (w889322.smul s (w889322.v361912 ζ)).Y (fun o => X o j) ∈ w816920 w.A (fun o => X o j) :=
      fun j => ⟨(w889322.smul s (w889322.v361912 ζ)).fix _ (w141772 j), (w889322.smul s (w889322.v361912 ζ)).mean _ (w141772 j)⟩
    have hsplit := (w734171 w.A w260200 hP hQ).2
    have w077374 : w381257 Finset.univ (fun j => (w889322.v361912 fun _ : Unit × Fin (m + 1) => w889322.w780036 (w := w) c).Y
        (fun o => X o j)) = c • w851296 w.A.tow058570 X' := by
      rw [w707145, w357961.w080701.w024786]
      exact (w154409 hK₁ _ hm₁).symm
    have w723079 : w381257 Finset.univ (fun j => (w889322.smul s (w889322.v361912 ζ)).Y (fun o => X o j)) =
        s • w381257 Finset.univ (fun α : (Unit × Fin κ) × Fin (m + 1) => (ζ ((), α.2)).Y fun o => X' o α) := by
      rw [w357961.w080701.w024786, w154409 hK₂ _ hm₂]
      refine w660159 fun j _ => ?_
      show s • w381257 Finset.univ (fun β => (ζ β).Y fun o => X o j β) = _
      exact w357961.w080701.w024786 _ _ _
    show w381257 Finset.univ (fun j : Fin κ =>
        (w889322.v361912 fun _ : Unit × Fin (m + 1) => w889322.w780036 (w := w) c).Y (fun o => X o j) ⊞₂
          (w889322.smul s (w889322.v361912 ζ)).Y (fun o => X o j)) =
      c • w851296 w.A.tow058570 X' ⊞₂ s • w381257 Finset.univ (fun α : (Unit × Fin κ) × Fin (m + 1) => (ζ ((), α.2)).Y fun o => X' o α)
    rw [← hsplit, w077374, w723079]
  rw [w926895 A hA, w926895 (fun o j => w961946 (A o j) (X o j)) hM, E2]
  exact key

end w920300.v359527.w664613.w950904

end
