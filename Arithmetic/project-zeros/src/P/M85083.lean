module
public import P.M12337

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace w883580.Field
open w357961

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

structure w490216 (T : v556251) (ω : Module.Basis D ℤ O) (f : ℕ) where
  u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)
  u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)
  pure : ∀ (κ : Type) [Fintype κ], T.v229830 (u κ)
  pure' : ∀ (κ : Type) [Fintype κ], T.v229830 (u' κ)
  w050415 : ∀ (κ : Type) [Fintype κ] [DecidableEq κ], w937777 T ω (u κ)
  w202664 : ∀ (κ : Type) [Fintype κ] [DecidableEq κ], w937777 T ω (u' κ)
  op : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), w796711 T ω t (u κ) ≤ u κ'
  sup : ∀ (κ : Type) [Fintype κ], u κ ⊔ u' κ = T.o.pow (κ × D)
  inf : ∀ (κ : Type) [Fintype κ], u κ ⊓ u' κ = ⊥
  rk : ∀ (κ : Type) [Fintype κ], T.v857391 (u κ) = f * Fintype.card κ

namespace w490216
variable {T : v556251} {ω : Module.Basis D ℤ O} {f : ℕ} (B : w490216 T ω f) {κ κ' : Type} [Fintype κ]
  [Fintype κ']

def w231743 (S : T.Sub (κ × D)) : Prop := Tendsto (fun φ : ℝ => T.rel S (T.w857491 (-φ) (B.u κ))) atTop (𝓝 0)

theorem w206807 : B.u κ ∈ T.C (κ × D) := (B.pure κ).1

theorem w381319 : B.u' κ ∈ T.C (κ × D) := (B.pure' κ).1

theorem w182413 (a b : ℝ) : T.w857491 a (B.u κ) ⊓ T.w857491 b (B.u' κ) = ⊥ := by
  refine le_antisymm ?_ bot_le
  calc T.w857491 a (B.u κ) ⊓ T.w857491 b (B.u' κ) ≤ T.w857491 (min a b) (B.u κ) ⊓ T.w857491 (min a b) (B.u' κ) :=
        inf_le_inf (v556251.w884251 (min_le_left a b) B.w206807) (v556251.w884251 (min_le_right a b) B.w381319)
    _ = ⊥ := by rw [← v556251.w328765 _ B.w206807 B.w381319, B.inf, v556251.w831405]

theorem w231743.mono {S S' : T.Sub (κ × D)} (h : B.w231743 S) (le : S' ≤ S) : B.w231743 S' :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
    (fun _ => w610480 le _)

theorem w231743.v479243 {S S' : T.Sub (κ × D)} (h : B.w231743 S) (h' : B.w231743 S') : B.w231743 (S ⊔ S') := by
  have := h.add h'
  rw [add_zero] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this (fun _ => bot_le)
    (fun _ => w338162 _ _ _)

theorem w601464 : B.w231743 (B.u κ) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with φ hφ
  refine (T.w644840 ?_).symm
  calc B.u κ = T.w857491 0 (B.u κ) := (v556251.w033000 B.w206807).symm
    _ ≤ T.w857491 (-φ) (B.u κ) := v556251.w884251 (by linarith) B.w206807

theorem w962654 : B.w231743 (⊥ : T.Sub (κ × D)) := w231743.mono B (w601464 B) bot_le

theorem w231743.w857491 {S : T.Sub (κ × D)} (hS : S ∈ T.C (κ × D)) (h : B.w231743 S) (r : ℝ) : B.w231743 (T.w857491 r S) := by
  have h2 : Tendsto (fun φ : ℝ => φ + r) atTop atTop := tendsto_atTop_add_const_right _ r tendsto_id
  refine (h.comp h2).congr (fun φ => ?_)
  show T.rel S (T.w857491 (-(φ + r)) (B.u κ)) = T.rel (T.w857491 r S) (T.w857491 (-φ) (B.u κ))
  rw [← v556251.w530617 r hS (T.w647272 _ _ B.w206807), ← v556251.w571527 r _ B.w206807, show r + -(φ + r) = -φ by ring]

theorem w831351 {S : T.Sub (κ × D)} (h : B.w231743 S) (ψ : ℝ) : S ⊓ T.w857491 ψ (B.u' κ) = ⊥ := by
  set Z := S ⊓ T.w857491 ψ (B.u' κ)
  have key : ∀ φ : ℝ, T.rel Z ⊥ ≤ T.rel S (T.w857491 (-φ) (B.u κ)) := fun φ => by
    have w512847 : Z ⊓ T.w857491 (-φ) (B.u κ) = ⊥ := by
      refine le_antisymm ?_ bot_le
      calc Z ⊓ T.w857491 (-φ) (B.u κ) ≤ T.w857491 (-φ) (B.u κ) ⊓ T.w857491 ψ (B.u' κ) :=
            le_inf inf_le_right (inf_le_left.trans inf_le_right)
        _ = ⊥ := B.w182413 _ _
    calc T.rel Z ⊥ = T.rel Z (T.w857491 (-φ) (B.u κ)) := by rw [← w512847, T.w961613]
      _ ≤ _ := w610480 inf_le_left _
  have h0 : T.rel Z ⊥ ≤ 0 := ge_of_tendsto' h key
  exact le_antisymm (T.strict (le_antisymm h0 bot_le)) bot_le

theorem w658667 {S S' : T.Sub (κ × D)} (h : B.w231743 S) (h' : B.w231743 S') (ψ : ℝ) :
    T.rel (S ⊔ T.w857491 ψ (B.u' κ)) (S' ⊔ T.w857491 ψ (B.u' κ)) = T.rel S S' := by
  set V := T.w857491 ψ (B.u' κ)
  have hW : S ⊓ (S' ⊔ V) = S ⊓ S' := by
    refine le_antisymm ?_ (inf_le_inf_left _ le_sup_left)
    have h1 : S ⊓ (S' ⊔ V) ⊔ S' = S' := by
      have e := w773985 V (le_sup_right : S' ≤ S ⊓ (S' ⊔ V) ⊔ S')
      rw [inf_eq_right.2 (sup_le inf_le_right le_sup_left)] at e
      rw [e]
      have : V ⊓ (S ⊓ (S' ⊔ V) ⊔ S') = ⊥ := by
        refine le_antisymm ?_ bot_le
        calc V ⊓ (S ⊓ (S' ⊔ V) ⊔ S') ≤ (S ⊔ S') ⊓ V :=
              le_inf (inf_le_right.trans (sup_le_sup_right inf_le_left _)) inf_le_left
          _ = ⊥ := w831351 B (w231743.v479243 B h h') ψ
      rw [this, sup_bot_eq]
    exact le_inf inf_le_left (le_sup_left.trans h1.le)
  rw [w722360 S (le_sup_right : V ≤ S' ⊔ V), ← T.w961613 S (S' ⊔ V), hW, T.w961613]

theorem w231743.v847465 {S : T.Sub (κ × D)} (h : B.w231743 S) (t : Matrix κ' κ O) : B.w231743 (w796711 T ω t S) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le) (fun φ => ?_)
  have hle : w796711 T ω t (T.w857491 (-φ) (B.u κ)) ≤ T.w857491 (-φ) (B.u κ') := by
    unfold w796711
    rw [← v556251.w956639 _ _ B.w206807]
    exact (v556251.w369498 _ (T.w944867 _ _ B.w206807) B.w206807).2 (B.op t)
  calc T.rel (w796711 T ω t S) (T.w857491 (-φ) (B.u κ')) ≤ T.rel (w796711 T ω t S) (w796711 T ω t (T.w857491 (-φ) (B.u κ))) :=
        w292405 _ hle
    _ ≤ T.rel S (T.w857491 (-φ) (B.u κ)) := w924590.w112482 _ _ _ _

theorem w103770 (r : ℝ) : T.w857491 r (T.o.pow (κ × D)) = T.w857491 r (B.u κ) ⊔ T.w857491 r (B.u' κ) := by
  rw [← v556251.w268126 _ B.w206807 B.w381319, B.sup]

end w490216

theorem w509531 {T : v556251} {ω : Module.Basis D ℤ O} {κ : Type} [Fintype κ] [DecidableEq κ]
    {S : T.Sub (κ × D)} (hS : S ∈ T.C (κ × D)) (h : w937777 T ω S) (r : ℝ) : w937777 T ω (T.w857491 r S) := fun a => by
  unfold w711097 w796711 at *
  rw [← v556251.w956639 _ _ hS]
  exact (v556251.w369498 _ (T.w944867 _ _ hS) hS).2 (h a)

end w883580.Field
