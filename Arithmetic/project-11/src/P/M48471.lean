import P.M74285
import P.M32113

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w999802
open w357961 w357961.w080701 w357961.w080701.w849039 w903466

namespace w204106
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {D : v873289 W} {η : ℝ} {l : ℝ≥0} {n : ℕ}

theorem w473205 (h : w080701.w478944 p η l) (L : w057328 D η l) (i : Fin n) :
    w762319 (fun A : w131897 → ZMod (p ^ n) => w170394 η l • (L.G (n - i)).up n A) ∧
      Le (fun A : w131897 → ZMod (p ^ n) => w170394 η l • (L.G (n - i)).up n A) fun A => w170394 η l • w851296 W A := by
  obtain ⟨w228972, -, le, -⟩ := w767388.w649889 h (L.good (n - i)) (Nat.sub_le n i)
  exact ⟨⟨fun g E hE => by rw [smul_comm, w228972.eqv g E hE], fun E hE => (w228972.w252960 E hE).smul _⟩, le.smul _⟩

theorem w523605 (h : w080701.w478944 p η l) (L : w057328 D η l) : Eqv (w078492 L n) := fun g E hE => by
  rw [w078492, w078492, w093033]
  exact w660159 fun i _ => (w473205 h L i).1.eqv g _ (((w834876 (E := fun i ω => E ω i)).1 hE).1 i)

theorem w928131 (h : w080701.w478944 p η l) (L : w057328 D η l) : Le (w078492 L n) fun E => w170394 η l • w851296 W E :=
    fun E E' hE => by
  have w140197 : w369767 fun ω (i : Fin n) => (E ω i, E' ω i) :=
    w063112.w523873 hE (Equiv.arrowProdEquivProdArrow _ _ _).symm
  obtain ⟨w405995, ind⟩ := (w834876 (E := fun i ω => (E ω i, E' ω i))).1 w140197
  have one := fun i => w250976.1 (w405995 i)
  have w043798 := fun i => w181844.shift (one i).1 (one i).2.2 (w181844.w656511 (fun ω => E' ω i))
  beta_reduce
  rw [w845605 (W := W) (e := fun i ω => E' ω i) (w250976.1 hE).2.1 Finset.univ (Z := E')
    fun ω ω' => by simp [funext_iff]]
  have split : ∀ A : w131897 → Fin n → ZMod (p ^ n), (∀ i, w369767 (fun ω => A ω i) ∧ Indep (fun ω => A ω i) (fun ω => E' ω i) ∧
      w704569 (fun ω => A ω i) fun ω => (E ω i, E' ω i)) →
      w078492 L n A ⊞₂ w170394 η l • w381257 Finset.univ (fun i => w851296 W fun ω => E' ω i) =
        w381257 Finset.univ fun i : Fin n => w170394 η l • (L.G (n - i)).up n (fun ω => A ω i) ⊞₂ w170394 η l • w851296 W fun ω => E' ω i :=
    fun A hA => by
    have hx := fun i => (w473205 h L i).1.eqv.v062926 (hA i).1
    have hV := fun i => w866599 (W := W) (one i).2.1.1
    refine w699895 ind (fun i => ⟨(w473205 h L i).1.w252960 _ (hA i).1, (hx i).mono (hA i).2.2⟩)
      (fun i => ⟨w386961 (one i).2.1.1, (hV i).mono (w181844.w240671 _ _)⟩) (fun i => ?_) _
    exact (w025576 (hA i).2.1 ((w473205 h L i).1.w252960 _ (hA i).1) (hx i) (hV i)).2 (w386961 (one i).2.1.1)
  rw [split (fun ω => E ω + E' ω) fun i => ⟨(w043798 i).1, (w043798 i).2, fun _ _ e => by
      simp only [Prod.mk.injEq] at e; simp only [Pi.add_apply, e.1, e.2]⟩,
    split E fun i => ⟨(one i).1, (one i).2.2, w181844.w918754 _ _⟩]
  exact w660159 fun i _ => w548543 (w473205 h L i).1.eqv (w473205 h L i).2 (one i).1 (one i).2.2 id

end w204106

theorem w206512 : w204106 := by
  intro p _ _ W _ n l θ R t J η D L q _ ch I _ h _ _ hI E hE hind
  have names : w704569 (fun ω (i : Fin n) => ch.X i ω) (w886509 I) := fun ω ω' e => funext fun i => by
    have := congrFun e ⟨ch.name i, hI i i.2⟩
    show ((ω (ch.name i) : ℕ) : ZMod (q i)) = ((ω' (ch.name i) : ℕ) : ZMod (q i))
    rw [show ω (ch.name i) = ω' (ch.name i) from this]
  refine (dist_eq_zero.2 ?_).le
  exact w548543 (w204106.w523605 h L) (w204106.w928131 h L) hE (hind.mono (w181844.w656511 E) names)
    fun z i => (((z i).val : ℤ) : ZMod (p ^ n))

end w439130.E.w999802
