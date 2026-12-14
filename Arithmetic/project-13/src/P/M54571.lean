import P.M84916
import P.M33362
import P.M48404
import P.M62620
import P.M00731
import P.M78471
import P.M01397
import P.M14970
import P.M12490
import P.M78430
import P.M34024
import P.M11907
import P.M71539
import P.M19389
import P.M97292
import P.M82011
import P.M41287
import P.M43590
import P.M04258
import P.M85496
import P.M71807
import P.M60356

namespace w439130.w906888
open w565755 w565755.v084879

theorem w359515 : w054904 :=
  w402841 w320743 w335872 w294239 w730641 w794365 w694103 w325416 w684214
      w779377
    w295492 w467470 w482920 w922798

end w439130.w906888

namespace w439130.w906888
open w565755 w565755.v084879

theorem w307039 : w517719 :=
  w596436 w349368 w230255 w434728 w230427 w926814 w798620
      (w347810 w320743)
    w435981 w763819 w051482 w013211 w089000 w103334

end w439130.w906888

noncomputable section
namespace w439130.w906888.w565755
open w439130.w906888

theorem w001472 : w257092 :=
  w200813 w481549 w072237 w559507 w008703 w529553 w856879 w492899
      w689555 w039581
    w945047 w232082 w714345 w311178 w051482 w181402

end w439130.w906888.w565755

end

namespace w439130.w906888

theorem w185140 : w932736 :=
  w565755.v249888.w012219 w565755.v249888.w852612 w565755.v249888.w240892
    w565755.v249888.w363936 w565755.v249888.w985189
        w565755.v249888.w864762

end w439130.w906888

namespace w439130.w906888
open w565755.v249888

theorem w500112 : w495261 :=
  w480264 w610244 w151852 w267310 w779101 w441513 w403599 w975893
      w649031 w491395
    w992848 w618151

end w439130.w906888

namespace w439130.w906888
open w565755 w565755.v249888

theorem w028551 : w017632 :=
  w343948 w320743 w481762 w082958 w809327 w013370

end w439130.w906888

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888
open w357961 w357961.w075803 w903466 w357961.w560388
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

namespace w248249
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {n : ℕ}

theorem w773667 {A : Type} [Fintype A] [DecidableEq A] {Z : A → w131897 → ZMod (p ^ n)}
    (w512847 : w369767 fun ω α => Z α ω) (L : A → ℤ) {a : A} (ha : L a = 1) :
    w369767 fun ω (_ : Unit) => ∑ β, (L β : ZMod (p ^ n)) * Z β ω := by
  let f : (A → ZMod (p ^ n)) →+ (Unit → ZMod (p ^ n)) :=
    { toFun := fun z _ => ∑ β, (L β : ZMod (p ^ n)) * z β
      map_zero' := by funext; simp
      map_add' := fun x y => by funext; simp [mul_add, Finset.sum_add_distrib] }
  have hf : Function.Surjective f := fun y => ⟨Pi.single a (y ()), by
    funext u
    simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
    simp [ha]⟩
  exact w512847.comp (w080701.w904530 f hf)

theorem w980481 : w012146 (1 : Matrix Unit Unit (v608917 p)) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h ()
  simp at this

section Rule
variable [NeZero p] {ζ : w745122 W n} {ξ : w672285 W n} {κ : ℝ}

theorem w571412 (F : w970193 ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A]
    {Z : A → w131897 → ZMod (p ^ n)}
    (w512847 : w369767 fun ω α => Z α ω) (L : A → ℤ) {a : A} (ha : L a = 1) (d : Unit × Fin n → ℝ≥0) :
    ξ Z (Matrix.of fun _ β => (L β : v608917 p)) d =
        ζ (fun _ : Unit => fun ω => ∑ β, (L β : ZMod (p ^ n)) * Z β ω) d := by
  have h := F.pull Z (Matrix.of fun _ β => L β) 1 d w512847 (w773667 w512847 L ha) w980481
  simp only [Matrix.of_apply, Matrix.one_mul] at h
  rw [F.base _ d (w773667 w512847 L ha)] at h
  rw [h]
  rfl

end Rule

theorem w666648 (lim : w521680) {M : w322504.{0} (w702044 p)} {x x' : ℕ → M.F} {y y' : M.F}
    (hx : w775657 p x y) (hx' : w775657 p x' y')
    (w305471 : ∃ C : ℝ, ∀ᶠ D in atTop, w623087 (x D) (x' D) (C / (p : ℝ) ^ D)) : y = y' := by
  obtain ⟨C, hC⟩ := w305471
  obtain ⟨c', hc'⟩ := hx'
  have hy' : w775657 p x y' := ⟨C + c', (hC.and hc').mono fun D h => by
    rw [add_div]
    exact h.1.trans h.2⟩
  exact (lim p M x).2.1 y y' hx hy'

end w248249

end w439130.w906888

end

end
