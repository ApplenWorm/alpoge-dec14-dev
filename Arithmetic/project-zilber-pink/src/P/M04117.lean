module
public import P.M23717
public import P.M33960
public import P.M26203

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388
open w903466 w080701

theorem Cone.w734597 {L : Type} [w694147 L] (gen : Set (w560912 L)) : w848504 {y | Cone gen y} :=
  ⟨.zero, fun c _ h => .smul c h, fun _ h _ h' => .box h h'⟩

theorem Cone.v509008 {L : Type} [w694147 L] {gen 𝒦 : Set (w560912 L)} (h : w848504 𝒦) (sub : gen ⊆ 𝒦)
    {y : w560912 L} (hy : Cone gen y) : y ∈ 𝒦 := by
  induction hy with
  | gen hy => exact sub hy
  | zero => exact h.zero
  | box _ _ ih ih' => exact h.box _ ih _ ih'
  | smul c _ ih => exact h.smul c _ ih

variable {p m : ℕ} [Fact p.Prime] {W : w630197 p} {D : v873289 W} (S : w911996 D) {γ : ℝ → ℝ≥0}
  {lam : ℝ≥0} {ι : ℕ ↪ ℕ} {g : w234091 p m} {d : ℕ}

def w077896 (g : w234091 p m) (d : ℕ) : Prop :=
  w278090 g d = w278090 1 d ∧ (v930599 g fun _ : Fin d => m + 1) = low p m d

theorem w557979 (g : w234091 p m) : ∀ᶠ d in atTop, w077896 g d :=
  (w952789 g).mono fun _ h => h.2

theorem w077896.w151758 (w104601 : w077896 g d) (l : Fin d) {j : ℕ} (hj : j ≤ m + 1) :
    v642264 (w080701.v099498 g l) j ≤ low p m d := by
  rw [← w104601.2]
  exact (w582036 _ hj).trans (le_iSup (fun k : Fin d => v642264 (w080701.v099498 g k) (m + 1)) l)

omit [Fact p.Prime] in
theorem w077896.w664234 (w104601 : w077896 g d) {l : ℕ} (hl : d ≤ l) : v663444 l ∈ w278090 g d := by
  rw [w104601.1]
  exact Submodule.subset_span ⟨l, hl, rfl⟩

namespace w911996

def w515110 (γ : ℝ → ℝ≥0) (ι : ℕ ↪ ℕ) (g : w234091 p m) (d : ℕ) : Set W.M.F :=
  {x | Cone {y | ∃ (l : Fin d) (j : ℕ), j ≤ m + 1 ∧
    y = S.G γ (m + 1) j (w357546 ι (w080701.v099498 g l))} x}

def w382262 (γ : ℝ → ℝ≥0) (lam : ℝ≥0) (ι : ℕ ↪ ℕ) (g : w234091 p m) (d : ℕ) : Set W.M.F :=
  {y | ∃ z ∈ S.w515110 γ ι g d, ∃ b : ℝ≥0, y = z ⊞₂ b • S.w379132 γ lam ι m d}

variable [W.IsDense] (ok : v364617 p γ lam)
include ok

theorem w989129 {j : Fin d → ℕ} (hj : ∀ l, j l ≤ m + 1) :
    S.w975828 γ ι (v930599 g j) ∈ S.w515110 γ ι g d := by
  rw [S.w561859 ok.pf hj, w595411]
  exact (Cone.w734597 _).w381257 fun l _ => Cone.gen ⟨l, j l, hj l, rfl⟩

theorem w009038 : w062227 (S.w515110 γ ι g d) := by
  obtain ⟨ℒ, flat, sub, -⟩ :=
    S.w500293 (n := m + 1) (E := fun l : Fin d => w357546 ι (w080701.v099498 g l)) (w536483 g d)
  have le : S.w515110 γ ι g d ⊆ ℒ := fun x => Cone.v509008 ⟨flat.zero, flat.smul, flat.box⟩
    (by rintro _ ⟨l, j, hj, rfl⟩; exact sub l _ (.gen (.inl ⟨γ, j, ok.pf, hj, rfl⟩)))
  exact ⟨Cone.zero, fun c _ h => Cone.smul c h, fun _ h _ h' => Cone.box h h',
    fun x hx y hy z hz => flat.add x (le hx) y (le hy) z (le hz)⟩

theorem w256930 {z : W.M.F} (hz : z ∈ S.w515110 γ ι g d) : v645707 z := by
  obtain ⟨a, rfl⟩ :=
    S.w066831 (E := fun l : Fin d => w357546 ι (w080701.v099498 g l)) ok.pf (w536483 g d) hz
  exact S.w826521 ok.pf (w536483 g d) a

theorem w252466 (w104601 : w077896 g d) {z : W.M.F} (hz : z ∈ S.w515110 γ ι g d) :
    w560912.w746031 (S.w975828 γ ι (low p m d)) (S.w379132 γ lam ι m d) z := by
  have o := (S.w358224 (ι := ι) ok m d).1
  refine o.w083920.2 (Cone.v509008 (𝒦 := {z | w903466.w478944 _ _ z})
    ⟨by simp [w903466.w478944], fun c _ h => h.smul c, fun _ h _ h' => w478944.box o h h'⟩ ?_ hz)
  rintro _ ⟨l, j, hj, rfl⟩
  rw [← S.w930692 ok.pf (w601781 g l) hj]
  exact o.w083920.1 (S.w573650 ok (w104601.w151758 l hj))

theorem w211138 (w104601 : w077896 g d) : w062227 (S.w382262 γ lam ι g d) := by
  have w224517 := (S.w358224 (ι := ι) ok m d).1
  exact (S.w009038 ok).shift w224517.symm fun x hx =>
    (add_comm _ _).trans (w224517.w083920.1 (S.w252466 ok w104601 hx))

theorem w341791 (w104601 : w077896 g d) {y : W.M.F} (hy : y ∈ S.w382262 γ lam ι g d) : v645707 y := by
  obtain ⟨z, hz, b, rfl⟩ := hy
  have top : S.w975828 γ ι (low p m d) ∈ S.w515110 γ ι g d := w104601.2 ▸ S.w989129 ok fun _ => le_rfl
  refine w286025 (S.w358224 ok m d).1 (S.w252466 ok w104601 hz) (fun a a' => ?_) b
  exact S.w256930 ok (Cone.box (Cone.smul a hz) (Cone.smul a' top))

theorem w996455 {N : w943200 p m} (h : v265048 g N) :
    ∀ᶠ d in atTop, S.w966821 γ lam ι N ∈ S.w382262 γ lam ι g d := by
  obtain ⟨d₀, j, hj, h⟩ := h
  have hj' {c d} (hc : c ≤ m + 1) (l : Fin d) :
      (if hl : (l : ℕ) < d₀ then j ⟨l, hl⟩ else c) ≤ m + 1 := by
    split_ifs; exacts [hj _, hc]
  rcases h with rfl | rfl
  · filter_upwards [eventually_ge_atTop d₀] with d hd
    rw [S.w530185 (w656289 g j), w359324 hd]
    exact ⟨_, S.w989129 ok (hj' (Nat.zero_le _)), 0, by simp⟩
  · filter_upwards [w557979 g, eventually_ge_atTop d₀] with d w104601 hd
    rw [w292403 hd, S.w710041 ok fun l hl => le_sup_right (a := v930599 g _) (w104601.w664234 hl),
      ← w104601.2, w530420 (hj' le_rfl)]
    exact ⟨_, S.w989129 ok (hj' le_rfl), 1, by rw [one_smul]⟩

theorem w695477 {y : W.M.F} (h : Cone (S.w966821 γ lam ι '' {N | v265048 g N}) y) :
    ∀ᶠ d in atTop, y ∈ S.w382262 γ lam ι g d := by
  induction h with
  | gen hy =>
    obtain ⟨N, hN, rfl⟩ := hy
    exact S.w996455 ok hN
  | zero => exact (w557979 g).mono fun d w104601 => (S.w211138 ok w104601).zero
  | box _ _ ih ih' =>
    filter_upwards [ih, ih', w557979 g] with d a b w104601
    exact (S.w211138 ok w104601).box _ a _ b
  | smul c _ ih =>
    filter_upwards [ih, w557979 g] with d a w104601
    exact (S.w211138 ok w104601).smul c _ a

end w911996
end w357961.w560388
