module

public import P.M77223
import P.M36795

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal
noncomputable section
namespace w357961.w534253.w357961.w560388.v362312
open _root_.w357961
open w903466 w080701 w894829
variable {K : Type} [Field K] {W : w058570 K} {Γ : Type} [Fintype Γ] [AddCommGroup Γ]

def w694462 (Γ : Type) [AddCommGroup Γ] : Γ × Γ ≃+ Γ × Γ where
  toFun c := (c.2, c.1 + c.2)
  invFun c := (c.2 - c.1, c.1)
  left_inv c := by simp
  right_inv c := by simp
  map_add' a b := Prod.ext rfl (add_add_add_comm _ _ _ _)

omit [AddCommGroup Γ] in
theorem w238697 {x : (w131897 → Γ) → W.M.F} (hx : w762319 x) (c : ℝ≥0) : w762319 fun E => c • x E :=
  ⟨fun g E hE => by rw [smul_comm, hx.eqv g E hE], fun E hE => (hx.w252960 E hE).smul c⟩

variable [W.IsDense] {x y : (w131897 → Γ) → W.M.F}
theorem w454546 (hx : w762319 x) (hy : w762319 y) (c : ℝ≥0) (hx' : w762319 (v551651 W c x))
    (hy' : w762319 (v551651 W c y)) {E E' V V' : w131897 → Γ} (h : w369767 (v908891 (v908891 E E') (v908891 V V'))) :
    w831599 (v908891 E V) ((x E' ⊞₂ c • w851296 W fun ω => E ω + E' ω) ⊞₂
      (y V' ⊞₂ c • w851296 W fun ω => V ω + V' ω)) = v551651 W c x E ⊞₂ v551651 W c y V := by
  have part : ∀ {A A' : w131897 → Γ} {z : (w131897 → Γ) → W.M.F}, w762319 z → w369767 (v908891 A A') →
      (fun u => w521195 u ∧ v050344 (v908891 A A') u) (z A' ⊞₂ c • w851296 W fun ω => A ω + A' ω) :=
    fun {A A' z} hz u =>
      have t : w369767 (v908891 A' fun ω => A ω + A' ω) := u.comp (w546029 (w694462 Γ).toEquiv)
      ⟨w797064 hz (w238697 w236607 c) t, ((w455288 hz.eqv (w238697 w236607 c).eqv).v062926 t).mono
        (w733382 (fun p : Γ × Γ => (p.2, p.1 + p.2)) _)⟩
  have bound := w137064 h.v255836 (w918754 E E') (w918754 V V') (part hx h.v206528).2
    (part hy h.snd).2 (part hx h.v206528).1 (w295944 hx.eqv c h.v206528 ▸ hx'.w252960 E h.v206528.v206528)
  rw [← w295944 hx.eqv c h.v206528, ← w295944 hy.eqv c h.snd,
    (w999140 _).1 (hy'.w252960 V h.snd.v206528)] at bound
  simpa using bound

theorem w088751 (hx : w762319 x) (hy : w762319 y) (c : ℝ≥0) (hx' : w762319 (v551651 W c x))
    (hy' : w762319 (v551651 W c y)) (h : Le x y) : Le (v551651 W c x) (v551651 W c y) := fun E V w736808 => by
  have F := w238697 w236607 (W := W) (Γ := Γ) c
  obtain ⟨B, hB, ind⟩ := w264918 (Γ × Γ) w736808.1
  have all : w369767 (v908891 (v908891 E fun ω => (B ω).1) (v908891 V fun ω => (B ω).2)) :=
    w782082 (w250976.2 ⟨w736808, hB, ind.symm⟩ : w369767 (v908891 (v908891 E V) B))
  have w043798 : w369767 (v908891 (v908891 (fun ω => E ω + V ω) fun ω => (B ω).1 + (B ω).2)
    (v908891 V fun ω => (B ω).2)) := all.w153800 id
  have step := w250391 (w694462 Γ) (w117118 hx F hy.eqv F.eqv h (w291415.smul c)) _ _ all
  simp only [v224196, Function.comp_def, w694462, AddEquiv.coe_mk, Equiv.coe_fn_mk] at step
  rw [← w454546 hx hy c hx' hy' all, ← w454546 hx hy c hx' hy' w043798, w232667]
  exact congrArg (w831599 (v908891 E V)) step

end w357961.w534253.w357961.w560388.v362312
