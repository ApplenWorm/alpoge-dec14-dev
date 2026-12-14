import P.M82657
import P.M74162

set_option autoImplicit false
noncomputable section
namespace w872523.P
open w357067.w664428 w299695

theorem w083164 (w210557 : w023956) : w907607 := by
  rintro K _ A - e g Φ R ⟨F, hj, hρ, -⟩ w774495 l
  obtain rfl := F.dim_eq
  obtain ⟨ε, hε⟩ := w357067.K.w286251 e
  obtain ⟨_, _, X, π, b⟩ := w043553 (g := w807688.dim (w691979 A)) (w321856 (w691979 A)) hε rfl
  obtain ⟨W, φ, n, -, -, z, w384715, -⟩ := w362200 (n := Fin (8 * w807688.dim (w691979 A))) b (Fintype.equivOfCardEq (by simp))
  obtain ⟨k, f, d, m, fx⟩ := w515290.field (A := w321856 (w691979 A)) (g := w807688.dim (w691979 A)) hε rfl
  refine ⟨k, f, d.trans (Nat.mul_le_mul_right _ (w938564 w774495 (Le.mul (Le.v576702 (Le.pow Le.v952775 (Le.mul Le.v952775 (Le.v570375 l))))
    Le.v952775))), m, fun k' le r hr => ?_⟩
  have x := F.w930496
  refine w515290.v537254 (A := w321856 (w691979 A)) (e := e) (P := F.period) (v := F.exp) (t := F.torsion) w210557 z (Φ.L.v663963 r)
    ⟨by have := F.w154870.1; rw [← hj] at this; exact this, F.w154870.2.1,
    fun z => (F.kernel z).1, F.map_torsion, fun U s u y => w595962.w420026 (A := w321856 (w691979 A)) (v := F.exp) y
      ⟨x.1, x.2, x.3, x.4⟩,
    by simp⟩ (by simp; omega) (fun σ => ⟨(w670872 (r σ)).1, (w670872 (r σ)).2⟩) hr (fun σ => w384715 _ (fx _ fun x m => e.injective
      ((hr σ x).trans (σ.2 ⟨_, le m⟩)))) fun σ N m m' q => ?_
  have := (F.w151986 (w670872 (r σ)) N m m').1 q
  rw [← hρ] at this
  exact this

end w872523.P
