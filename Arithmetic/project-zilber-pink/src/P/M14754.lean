import P.M77125
import P.M74762

set_option autoImplicit false
noncomputable section
namespace w581521.v405338
open Matrix Set w581521.v568754 w581521.w234091 w581521.w234091.w544874 MvPolynomial
open v805736.w446365 (w844588 w253824)
open w810138.F (w357546 v383889)
open w581521.w964983 (v930430 w488775)
variable {D' : w063846} {κ : Type} [Fintype κ] {θ : w295602 D'.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} {δ r : ℕ}

variable (θ δ) in
def w887069 (y : Fin r → w295602 D'.n ℝ) : Set (w295602 D'.n ℝ) := {p ∈ {p ∈ D'.X | v593690 θ δ (Fin.cons p y : Fin (r + 1) → _)} |
  ¬ v383889 D'.X θ D'.w245002 {p ∈ D'.X | v593690 θ δ (Fin.cons p y : Fin (r + 1) → _)} p}
variable (v : w579524) (zp : w789668) (fb : w811979) (B : D'.Base 3 θ 𝒯)
include v zp fb B
theorem v777704 (t : ℕ) : ∀ (D : w063846) (π : Fin r → w295602 D.n ℝ → w295602 D'.n ℝ) 𝓕, (∀ l, w799124 D D' (π l)) → v080436 D (D.w499190 3) 𝓕 →
    ∀ Z, w810138.F.w989219 D.X 𝓕 Z → ∃ Y c, w810138.F.v556251 D.X 𝓕 Y ∧ ¬ Z ⊆ Y ∧ ∀ x ∈ Z, x ∉ Y →
      (D.sd x : ℤ) < w810138.F.w316019 D.X 𝓕 D.w060384 Z + t → w133511 θ c (w887069 θ δ fun l => π l x) := by
  induction t with
  | zero => exact fun D π 𝓕 _ a Z z => (a.v187697 v zp z).imp fun Y y => ⟨0, y.1, y.2.1, fun x u w k =>
      absurd (y.2.2 x u w) (by simpa using k)⟩
  | succ t ih =>
    intro D π 𝓕 p a Z z
    obtain ⟨E, e, h⟩ := v592540 D D'
    have b := w441847 v (w365333 v.lv ((v.w899098 E).1 3 three_pos))
    have a' := w043570 v B
    have n0 : ¬ Z ⊆ ∅ := fun l => z.2.1.ne_empty (subset_empty_iff.1 l)
    have c0 := (v.n1 _ _ _ b.n).1 _ _ (w508553 h v (w533209 h v) a a' b z.1 (V := D'.X) ⟨∅, empty_subset _, by simp⟩)
      (w069277 v B b (δ := δ) (π := Fin.cons (fun z i => z (e (.inr i))) fun l z => π l fun i => z (e (.inl i)))
        (Fin.cases (v675756 v h).2 fun l => (p l).comp (v675756 v h).1))
    have q : ∀ x y, (fun l => (Fin.cons (fun z i => z (e (.inr i))) fun l z => π l fun i => z (e (.inl i)) :
        Fin (r + 1) → w295602 E.n ℝ → w295602 D'.n ℝ) l (w426023 e x y)) = Fin.cons y fun l => π l x := fun x y =>
      funext (Fin.cases (w878830 _ _) fun l => congrArg (π l) (w243096 _ _))
    by_contra H
    obtain ⟨W, l, w, k⟩ := w717044 v.n1 b.n (T := fun W => ∃ Y c, w810138.F.v556251 D.X 𝓕 Y ∧ ¬ Z ⊆ Y ∧ ∀ x ∈ Z, x ∉ Y →
      (D.sd x : ℤ) < w810138.F.w316019 D.X 𝓕 D.w060384 Z + (t + 1 : ℕ) → w133511 θ c (w887069 θ δ (fun l => π l x) ∩ v276258 e x W))
      ⟨∅, 0, a.n.empty, n0, fun _ _ _ _ => w030853 fun _ u => u.2.elim⟩
      (fun _ _ _ ⟨Y, c, w223984, y2, w501625⟩ ⟨Y', c', w617143, w020316, w209388⟩ l => ⟨_, _, a.n.union _ _ w223984 w617143,
        fun m => (z.2.2 _ _ w223984 w617143 m).elim y2 w020316, fun x u w k => ((w501625 x u (not_or.1 w).1 k).v005054 (w209388 x u (not_or.1 w).2 k)).mono
          fun _ s => (l s.2).imp (And.intro s.1) (And.intro s.1)⟩) c0
      fun ⟨Y, c, w223984, y2, w501625⟩ => H ⟨Y, c, w223984, y2, fun x u w k => (w501625 x u w k).mono fun y s => ⟨s, w299174.2 ⟨u, s.1.1⟩,
        (w719340 h x y).2 ⟨w253824 z.1 u, s.1.1⟩, (congrArg (v593690 θ δ) (q x y)).mpr s.1.2⟩⟩
    have w579066 : ¬ W ⊆ ∅ := fun l => w.2.1.ne_empty (subset_empty_iff.1 l)
    obtain ⟨m, c, W', f1, f2, w207706, w816711, w337210⟩ := w255853 v B a h b w fb z fun x y u => (w299174.1 (l u).1).1
    have m0 : m ≠ 0 := fun o => k W' f1 f2 ⟨∅, c, a.n.empty, n0, fun x _ _ _ => (w337210 o x).mono inter_subset_right⟩
    obtain ⟨Y, c', w223984, y2, w501625⟩ := ih E (fun l z => π l fun i => z (e (.inl i))) _ (fun l => (p l).comp (v675756 v h).1) b W w
    refine k _ (b.n.union _ _ f1 w223984) (fun m => (w.2.2 _ _ f1 w223984 m).elim f2 y2) ⟨∅, c', a.n.empty, n0, fun x _ _ d =>
      w030853 fun y u => ?_⟩
    obtain ⟨F, g1, g2, w731638, w969539⟩ := w816711 x y ⟨u.2.1, (not_or.1 u.2.2).1⟩
    have s := w411932 v B a h b w (Z := Z) (V := {p ∈ D'.X | v593690 θ δ (Fin.cons p fun l => π l x : Fin (r + 1) → _)})
      (fun Y w223984 y2 => by_contra fun w501625 => k ∅ b.n.empty w579066 ⟨Y, 0, w223984, w501625, fun x _ o _ =>
      w030853 fun y u => (o (y2 x y u.2.1)).elim⟩) g1 g2 w731638 (fun s i => ⟨w253824 g1.1 i,
        (congrArg (v593690 θ δ) (q x s)).mp (l (w731638 s i)).2.2⟩) (by omega) (by omega) u.1.2
    have := w501625 _ u.2.1 (not_or.1 u.2.2).2 (by omega)
    simp only [w243096] at this
    exact this.mono inter_subset_left
theorem w002935 (δ r : ℕ) : ∃ c, ∀ y : Fin r → w295602 D'.n ℝ, (∀ l, y l ∈ D'.X) → w133511 θ c (w887069 θ δ y) := by
  obtain ⟨D, π, p, o⟩ := w857491 v D' r
  have a := w441847 v (w365333 v.lv ((v.w899098 D).1 3 three_pos))
  by_contra H
  obtain ⟨Z, -, z, k⟩ := w717044 v.n1 a.n (T := fun W => ∃ c, ∀ x ∈ W, w133511 θ c (w887069 θ δ fun l => π l x)) (V := D.X) ⟨0, nofun⟩
    (fun _ _ _ ⟨c, y⟩ ⟨c', z⟩ l => ⟨c + c', fun x u => (l u).elim (fun s => (y x s).le le_self_add) fun s => (z x s).le le_add_self⟩)
    ⟨∅, empty_subset _, by simp⟩ fun ⟨c, y⟩ => H ⟨c, fun s u => let ⟨x, i, j⟩ := o s u; j ▸ y x i⟩
  obtain ⟨Y, c, w223984, y2, w501625⟩ := v777704 v zp fb B (δ := δ) (D.n + 1) D π _ p a Z z
  refine k Y w223984 y2 ⟨c, fun x u => w501625 x u.1 u.2 ?_⟩
  obtain ⟨T, t⟩ := (a.snd v).2 Z z
  have := w986837 v.n1 a.n t.1.2
  have : D.sd x ≤ D.n := (Nat.div_le_self _ _).trans ((Submodule.finrank_le _).trans (Module.finrank_fin_fun ℝ).le)
  rw [w873941 v.n1 a.n t]
  omega
theorem w312980 (δ : ℕ) : ∃ c, ∀ V, v468098 D'.X θ δ V → w133511 θ c {p ∈ V | ¬ v383889 D'.X θ D'.w245002 V p} := by
  obtain ⟨μ, h⟩ := v954721 (X := D'.X) (θ := θ) δ
  choose c k using w002935 v zp fb B δ
  refine ⟨(Finset.range (μ + 1)).sup c, fun V u => ?_⟩
  obtain ⟨r, l, y, a, rfl⟩ := h V u
  exact (k r y a).le (Finset.le_sup (Finset.mem_range_succ_iff.2 l))

end w581521.v405338
