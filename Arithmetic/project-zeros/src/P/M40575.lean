module
public import P.M01257
public import P.M58930

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace w357961.w080701.w086414

section w206673
variable {k : Type} [Field k] [DecidableEq k]

theorem w827918 (γ : GL (Fin 2) k) {N : Finset (OnePoint k)} (hN : ∀ v ∈ N, γ • v ∈ N)
    (hγ : ∀ v ∈ N, γ • γ • v = v) {a : ℕ} (ha : Even a) {f g : k[X]} (h : IsCoprime f g)
    (hpos : 0 < w203314 (fun _ => a) N f g) (s : OnePoint k) : γ • w689577 f g (γ • s) = w689577 f g s := by
  obtain ⟨hB, w889255, w617146⟩ := w106976 γ (fun _ => a) N id (γ • ·) h
  obtain ⟨hF, w983202, w704305⟩ := w429592 γ (fun _ => a) N id (γ • ·) hB
  have back : w057002 (fun _ => a) N (fun v => γ • id v) (γ • ·) f g = w203314 (fun _ => a) N f g := by
    unfold w203314 w057002
    congr 1
    exact Finset.sum_nbij' (γ • ·) (γ • ·) hN hN hγ hγ fun _ _ => rfl
  have key : ∀ {F G : k[X]}, w057002 (fun _ => a) N id (fun v => γ • γ • v) F G = w203314 (fun _ => a) N F G :=
    fun {F G} => by
      unfold w203314 w057002
      congr 1
      exact Finset.sum_congr rfl fun v w573381 => by simp only [id, hγ v w573381]
  have pos := hpos
  rw [← back, ← w889255, ← w983202, key] at pos
  rw [congrFun (w556195 h hF (w402231 (fun _ => ha) h hF hpos pos)) s, w704305, w617146]

def v754757 (h2 : (2 : k) ≠ 0) : GL (Fin 2) k :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![4, -12; 1, -4] (by
    rw [Matrix.det_fin_two_of]
    intro h
    exact h2 (mul_self_eq_zero.1 (by linear_combination -h)))

omit [DecidableEq k] in
private theorem w797845 (h2 : (2 : k) ≠ 0) : (v754757 h2 : Matrix (Fin 2) (Fin 2) k) = !![4, -12; 1, -4] :=
  rfl

theorem w643522 (h2 : (2 : k) ≠ 0) {s t : k} (hs : s ≠ 4) (e : 4 * s - 12 = t * (s - 4)) :
    v754757 h2 • (s : OnePoint k) = t := by
  have hs' : s + -4 ≠ 0 := by rwa [← sub_eq_add_neg, sub_ne_zero]
  simp [OnePoint.smul_some_eq_ite, w797845, hs']
  rw [div_eq_iff hs']
  linear_combination e

theorem w456197 (h2 : (2 : k) ≠ 0) {s : OnePoint k} (hs : v754757 h2 • s = s) :
    s = (6 : k) ∨ s = (2 : k) := by
  induction s using OnePoint.rec with
  | infty => simp [w797845, OnePoint.smul_infty_eq_ite] at hs
  | coe x =>
    have hx : x + -4 ≠ 0 := fun hx => by simp [w797845, OnePoint.smul_some_eq_ite, hx] at hs
    simp [w797845, OnePoint.smul_some_eq_ite, hx] at hs
    have e := (div_eq_iff hx).1 hs
    have : (x - 6) * (x - 2) = 0 := by linear_combination -e
    rcases mul_eq_zero.1 this with h | h
    · exact .inl (by rw [sub_eq_zero.1 h])
    · exact .inr (by rw [sub_eq_zero.1 h])

theorem w947725 (h2 : (2 : k) ≠ 0) : v754757 h2 • ((0 : k) : OnePoint k) = (3 : k) :=
  w643522 h2 (fun h => h2 (mul_self_eq_zero.1 (by linear_combination -h))) (by ring)

theorem w737301 (h2 : (2 : k) ≠ 0) : v754757 h2 • ((3 : k) : OnePoint k) = (0 : k) :=
  w643522 h2 (fun h => h2 (by linear_combination -2 * h)) (by ring)

theorem w363872 (h2 : (2 : k) ≠ 0) : v754757 h2 • ((2 : k) : OnePoint k) = (2 : k) :=
  w643522 h2 (fun h => h2 (by linear_combination -h)) (by ring)

theorem w031266 (h2 : (2 : k) ≠ 0) : v754757 h2 • ((6 : k) : OnePoint k) = (6 : k) :=
  w643522 h2 (fun h => h2 (by linear_combination h)) (by ring)
end w206673

variable {p : ℕ} [Fact p.Prime]

theorem w350660 {v : OnePoint (ZMod p)} :
    v ∈ w070878 p ↔ v = (0 : ZMod p) ∨ v = (2 : ZMod p) ∨ v = (3 : ZMod p) := by
  show v ∈ ({0, 2, 3} : Finset (ZMod p)).map ⟨(↑), OnePoint.coe_injective⟩ ↔ _
  simp only [Finset.mem_map, Finset.mem_insert, Finset.mem_singleton, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases hx with rfl | rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl) <;> exact ⟨_, by simp, rfl⟩

theorem w918267 (hp : 7 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 p).1 h')
  omega

theorem w777147 (hp : 7 ≤ p) {a : ℕ} (ha : Even a) {f g : (ZMod p)[X]} (h : IsCoprime f g)
    (hpos : 0 < w203314 (fun _ => a) (w070878 p) f g) :
    w689577 f g ((6 : ZMod p) : OnePoint _) = (6 : ZMod p) ∨
      w689577 f g ((6 : ZMod p) : OnePoint _) = (2 : ZMod p) := by
  have h2 := w918267 hp
  have hN : ∀ v ∈ w070878 p, v754757 h2 • v ∈ w070878 p ∧ v754757 h2 • v754757 h2 • v = v := fun v w573381 => by
    rcases w350660.1 w573381 with rfl | rfl | rfl <;>
      simp [w350660, w947725, w363872, w737301]
  refine w456197 h2 ?_
  have := w827918 (v754757 h2) (fun v w573381 => (hN v w573381).1) (fun v w573381 => (hN v w573381).2) ha h hpos (6 : ZMod p)
  rwa [w031266] at this

end w357961.w080701.w086414
