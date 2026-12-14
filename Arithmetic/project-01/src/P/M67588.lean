import P.M87200

set_option autoImplicit false
noncomputable section
namespace w399838.K
open Finset w060607 Matrix P
attribute [local irreducible] w857491

structure Sc where
  F : ℕ → ℕ
  R : ℕ
  mono : Monotone F
  le : ∀ x, w524132 x → w857491^[99] x ≤ F x
  w641148 : w524132 R
def v940888 (m : ℕ) {R : ℕ} (b : w524132 R) : Sc := ⟨ack (m + 4), R, ack_mono_right _, fun _ b => (w844177 (v224196 b)).trans (ack_le_ack (by omega) le_rfl), b⟩
def w975141 {R : ℕ} (b : w524132 R) : Sc := v940888 2 b
def w601798 {F : ℕ → ℕ} (g : w265480 F) {R : ℕ} (b : w524132 R) : Sc := ⟨F, R, g.mono, fun x b => ((w461592 b).trans (w214441 8 _)).trans (g.le x), b⟩
namespace Sc
variable (s : Sc) {i j : ℕ}
def v836415 (j : ℕ) : ℕ := s.F^[j] s.R
theorem v639272 (j : ℕ) : s.v836415 (j + 1) = s.F (s.v836415 j) := Function.iterate_succ_apply' _ _ _
theorem w774495 (j : ℕ) : w524132 (s.v836415 j) := j.rec s.w641148 fun j b => b.trans (((w180749 _ _).trans (s.le _ b)).trans (s.v639272 j).ge)
theorem v512875 (j : ℕ) (k : ℕ) (h : k ≤ 99 := by omega) : w857491^[k] (s.v836415 j) ≤ s.v836415 (j + 1) :=
  (w761155 h _).trans ((s.le _ (s.w774495 j)).trans (s.v639272 j).ge)
theorem up (h : i ≤ j := by omega) : s.v836415 i ≤ s.v836415 j := monotone_nat_of_le_succ (s.v512875 · 0) h
end Sc
theorem w349825 {F : ℕ → ℕ} (g : w265480 F) {j n : ℕ} (h : j ≤ 9 * n) (R : ℕ) : A j R ≤ F^[n] R :=
  (Function.monotone_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) h R).trans ((congrFun (Function.iterate_mul _ 9 n) R).trans_le
    (g.mono.le_iterate_of_le g.le n R))

class w219439 (s : Sc) (n : ℕ) (j : outParam ℕ) : Prop where le : n ≤ s.v836415 j
variable {s : Sc} {i j k l m n : ℕ} {K α β γ σ τ υ ι E : Type}
theorem o097893 (s : Sc) (n k : ℕ) {j : ℕ} [h : w219439 s n j] (l : j ≤ k := by first | decide | omega) : n ≤ s.v836415 k := h.le.trans (s.up l)
namespace w219439
class w931890 (b : Bool) : Prop where h : b = true
instance : w931890 (no_index true) := ⟨rfl⟩
instance (priority := 10) v458496 [h : w931890 (Nat.ble n 65536)] : w219439 s (no_index (OfNat.ofNat n)) 0 := ⟨v224196 s.w641148 (Nat.le_of_ble_eq_true h.h)⟩
instance v836415 : w219439 s (s.v836415 j) j := ⟨le_rfl⟩
instance w075493 {R : ℕ} {b : w524132 R} : w219439 (w975141 b) R 0 := ⟨le_rfl⟩
instance w938283 {F R} {g : w265480 F} {b : w524132 R} : w219439 (w601798 g b) R 0 := ⟨le_rfl⟩
instance w958385 {R : ℕ} {b : w524132 R} : w219439 (v940888 k b) R 0 := ⟨le_rfl⟩
section
variable [a : w219439 s m i] [b : w219439 s n j]
instance mul : w219439 s (m * n) (max i j + 1) := ⟨(v904578 (o097893 s m _) (o097893 s n _)).trans (s.v512875 _ 1)⟩
instance add : w219439 s (m + n) (max i j + 1) := ⟨le_trans (by nlinarith [o097893 s m (max i j), o097893 s n (max i j)]) ((v032406 _).trans (s.v512875 _ 1))⟩
instance pow : w219439 s (m ^ n) (max i j + 1) := ⟨(v049081 ((o097893 s m _).trans (Nat.le_add_right _ _)) ((o097893 s n _).trans (Nat.le_add_right _ _))).trans
  (s.v512875 _ 1)⟩
instance w382937 : w219439 s (max m n) (max i j) := ⟨max_le (o097893 s m _) (o097893 s n _)⟩
omit b
instance v236714 : w219439 s m.factorial (i + 1) := ⟨((Nat.factorial_le a.le).trans (w414567 _)).trans (s.v512875 _ 1)⟩
instance v121055 : w219439 s (m - n) i := ⟨(Nat.sub_le _ _).trans a.le⟩
instance v964276 : w219439 s (m / n) i := ⟨(Nat.div_le_self _ _).trans a.le⟩
instance w370625 : w219439 s (range m).card i := ⟨(card_range m).trans_le a.le⟩
instance val (x : Fin m) : w219439 s x.1 i := ⟨x.2.le.trans a.le⟩
theorem v694194 {σ : Type} {u v : Fintype σ} (e : @Fintype.card σ v = m) : w219439 s (@Fintype.card σ u) i :=
  ⟨(Subsingleton.elim u v ▸ e :).trans_le a.le⟩
instance fin {_ : Fintype (Fin m)} : w219439 s (Fintype.card (Fin m)) i := v694194 (Fintype.card_fin m)
end
instance v791575 {_ : Fintype Unit} : w219439 s (Fintype.card Unit) 0 := v694194 (a := ⟨v224196 s.w641148⟩) Fintype.card_unit
instance empty {_ : Fintype Empty} : w219439 s (Fintype.card Empty) 0 := v694194 (a := ⟨v224196 s.w641148⟩) Fintype.card_empty
instance v910029 {_ : Fintype Bool} : w219439 s (Fintype.card Bool) 0 := v694194 (a := ⟨v224196 s.w641148⟩) Fintype.card_bool
section
variable [Fintype σ] [Fintype τ] [a : w219439 s (Fintype.card σ) i] [w219439 s (Fintype.card τ) j]
instance w938532 {_ : Fintype (σ × τ)} : w219439 s (Fintype.card (σ × τ)) (max i j + 1) := v694194 (Fintype.card_prod σ τ)
instance w942729 {_ : Fintype (σ ⊕ τ)} : w219439 s (Fintype.card (σ ⊕ τ)) (max i j + 1) := v694194 (Fintype.card_sum (α := σ) (β := τ))
instance v688623 {_ : Fintype (τ → σ)} : w219439 s (Fintype.card (τ → σ)) (max i j + 1) := by classical exact v694194 Fintype.card_fun
instance opt {_ : Fintype (Option σ)} : w219439 s (Fintype.card (Option σ)) (max i 0 + 1) := v694194 (a := add (b := ⟨v224196 s.w641148⟩)) Fintype.card_option
instance w254384 {p : σ → Prop} {_ : Fintype {x // p x}} : w219439 s (Fintype.card {x // p x}) i := ⟨(Fintype.card_subtype_le p).trans a.le⟩
instance (priority := 100) v208596 (t : Finset σ) : w219439 s t.card i := ⟨t.card_le_univ.trans a.le⟩
end
instance w141647 : w219439 s (v811181 K K) 0 := ⟨v224196 s.w641148 (k := 1)⟩
instance w738066 : w219439 s (v811181 ℝ ℂ) 0 := ⟨v224196 s.w641148 (k := 2)⟩
instance w040526 : w219439 s (v811181 K Unit) 0 := ⟨Fintype.card_empty.trans_le (Nat.zero_le _)⟩
variable [v405338 K α] [v405338 K β] [w219439 s (v811181 K α) i] [w219439 s (v811181 K β) j] {_ : Fintype σ} {_ : Fintype τ} [w219439 s (Fintype.card σ) k]
  [w219439 s (Fintype.card τ) l]
instance w685666 : w219439 s (v811181 K (α × β)) (max i j + 1) := v694194 (m := v811181 K α + v811181 K β) Fintype.card_sum
instance v534279 : w219439 s (v811181 K (σ → α)) (max k i + 1) := v694194 (m := Fintype.card σ * v811181 K α) (Fintype.card_prod _ _)
instance w514658 : w219439 s (v811181 K (Matrix σ τ α)) (max k (max l i + 1) + 1) := v534279 (α := τ → α)
end w219439

variable [Field K] [v405338 K α] [v405338 K β] [v405338 K γ] [v405338 K E]
class w779472 (K : Type) [Field K] (s : Sc) {β : Type} [v405338 K β] (b : β) (j : outParam ℕ) : Prop where al : w436018 K (s.v836415 j) b
class v921748 (K : Type) [Field K] (s : Sc) {α β : Type} [v405338 K α] [v405338 K β] (f : α → β) (j : outParam ℕ) : Prop where
  c : v811181 K α ≤ s.v836415 j
  h : w704041 K (s.v836415 j) f
class w299855 (K : Type) [Field K] (s : Sc) {α β : Type} [v405338 K α] [v405338 K β] (f : α → β) (j : outParam ℕ) : Prop where p : v921748 K s f j
variable (K β) in
class w900565 [AddCommGroup β] : Prop where add : ∀ x y : β, v405338.e (K := K) (x + y) = v405338.e x + v405338.e y
variable (K E) in
class w682062 [CommRing E] : Prop extends w900565 K E where
  prod : ∀ {α ι : Type} [v405338 K α] {R : ℕ}, w524132 R → v811181 K α ≤ R → ∀ {t : Finset ι} {f : ι → α → E}, t.card ≤ R → (∀ i ∈ t, w704041 K R (f i)) →
    w704041 K (w857491^[28] R) fun a => ∏ i ∈ t, f i a
  al : ∀ {R : ℕ} {z : E}, w524132 R → w123946 R z → w436018 K (w857491^[8] R) z
  la : ∀ {R : ℕ} {z : E}, w524132 R → w436018 K R z → w123946 (w857491^[8] R) z
instance : w682062 K K where
  add _ _ := rfl
  prod _ n _ _ c h := mono (v227210 n c h) (w761155 (by omega) _)
  al _ h _ := w758391 h (w180749 _ _)
  la _ h := w758391 (h ()) (w180749 _ _)
instance : w682062 ℝ ℂ where
  add _ _ := funext fun j => by fin_cases j <;> rfl
  prod b n _ _ := w752058 b n
  al b := w876758 b
  la {R z} b h := (congrArg _ (Complex.re_add_im z)).mp (w467931 (R := w857491^[4] R) (w758391 (w174985 Complex.ofRealHom (h (0 : Fin 2))) (w180749 4 R))
    (w722621 (w174985 Complex.ofRealHom (h (1 : Fin 2))) (w962425 b 1 (by omega) (by simp)) (v224196 b)) ((v224196 b).trans (w180749 4 R)))
section
variable [AddCommGroup α] [AddCommGroup β] [u : w900565 K α] [v : w900565 K β] [Fintype σ] [Fintype τ]
instance : w900565 K (α × β) := ⟨fun x y => funext (Sum.rec (congrFun (u.add x.1 y.1)) (congrFun (v.add x.2 y.2)))⟩
instance : w900565 K (σ → α) := ⟨fun x y => funext fun j => congrFun (u.add (x j.1) (y j.1)) j.2⟩
instance : w900565 K (Matrix σ τ α) := inferInstanceAs (w900565 K (σ → τ → α))
instance w779472.v665726 : w779472 K s (0 : β) 0 := ⟨fun j => (congrFun (AddMonoidHom.mk' _ v.add).map_zero j).symm ▸ w031921 (v224196 s.w641148)⟩
end
namespace w779472
theorem up {b : β} (h : w779472 K s b i) (l : i ≤ j := by omega) : w436018 K (s.v836415 j) b := fun x => w758391 (h.al x) (s.up l)
instance mk' {a : α} {b : β} [h : w779472 K s a i] [h' : w779472 K s b j] : w779472 K s (a, b) (max i j) := ⟨Sum.rec h.up h'.up⟩
instance (priority := 100) v987712 [Fintype σ] {b : σ → β} {x : σ} [h : w779472 K s b i] : w779472 K s (b x) i := ⟨fun y => h.al (x, y)⟩
instance (priority := 100) row [Fintype σ] [Fintype τ] {b : Matrix σ τ β} {x : σ} [h : w779472 K s b i] : w779472 K s (b x : τ → β) i :=
  ⟨fun y => h.al (x, y)⟩
instance v308409 [Field E] [r : w682062 K E] {z : E} [h : w779472 K s z i] : w779472 K s z⁻¹ (i + 1) :=
  ⟨fun y => w758391 (r.al ((s.w774495 i).trans (w180749 8 _)) (w128281 (r.la (s.w774495 i) h.al)) y) (s.v512875 i 16)⟩
variable [CommRing E] [r : w682062 K E]
theorem v376620 {z : E} (h : w123946 (s.v836415 i) z) : w779472 K s z (i + 1) := ⟨fun y => w758391 (r.al (s.w774495 i) h y) (s.v512875 i 8)⟩
instance int {c : ℤ} [h : w219439 s c.natAbs i] : w779472 K s (c : E) (i + 1) := v376620 (w511838 ((Int.natCast_natAbs c).ge.trans (Int.ofNat_le.2 h.le)) (v224196 (s.w774495 i)))
instance v284890 [h : w219439 s n i] : w779472 K s (n : E) (i + 1) := Int.cast_natCast (R := E) n ▸ int (c := n) (h := h)
instance v122109 : w779472 K s (1 : E) 1 := Nat.cast_one (R := E) ▸ v284890 (h := ⟨v224196 s.w641148⟩)
instance v458496 [n.AtLeastTwo] [w219439.w931890 (Nat.ble n 65536)] : w779472 K s (no_index (OfNat.ofNat n) : E) 1 := v284890 (h := .v458496)
instance v825352 [v405338 K ℂ] [w682062 K ℂ] : w779472 K s Complex.I 1 := v376620 (w962425 (s.w774495 0) 1 (by omega) (by simp))
end w779472

end w399838.K
