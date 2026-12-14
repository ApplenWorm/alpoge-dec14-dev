import P.M27608
import P.M75429

set_option autoImplicit false
noncomputable section
namespace w056784.C.w751117
open w810138 Matrix Complex w299695 w299695.P
open w810138.w468798 (w541248 sym w624951)
variable {g M : ℕ}

def Q (c : w529675 g M) (b : ℕ) (F : w541248 g → w217210 g → ℂ) : Prop :=
  (∀ v ∈ w583508 g, w043594 (F v)) ∧ v921748 (w924294 M) b fun v => w268332 M c (F v) v / w744651 M v
def v804134 (M : ℕ) (v : w541248 g) (i : Option (Fin g)) (u : w217210 g) : ℂ := i.elim 1 fun i => w951289 M v i u
variable {c : w529675 g M} {b b' : ℕ} {F F' : w541248 g → w217210 g → ℂ}
theorem Q.mono (h : Q c b F) (hb : b ≤ b' := by norm_num) : Q c b' F := ⟨h.1, h.2.mono hb⟩
theorem Q.congr (h : Q c b F) (e : ∀ v ∈ w583508 g, ∀ u, F' v u = F v u) : Q c b F' :=
  ⟨fun v w573381 => by rw [funext (e v w573381)]; exact h.1 v w573381, h.2.congr fun v w573381 => by rw [funext (e v w573381)]⟩
variable (w664351 : w878967)
include w664351
theorem Q.add (h : Q c b F) (h' : Q c b F') : Q c b fun v u => F v u + F' v u :=
  ⟨fun v w573381 => w476676 w664351 (h.1 v w573381) (h'.1 v w573381), (h.2.add h'.2).congr fun v w573381 => by
    rw [(w289422 w664351 M c).add' (w555021 w664351 w573381) (h.1 v w573381) (h'.1 v w573381), add_div]⟩
theorem Q.mul (h : Q c b F) (a : w314287 g M ⊕ (Fin g × Fin g) ⊕ Fin g × Fin g) : Q c (b + 1) fun v u => w924294 M a v * F v u :=
  ⟨fun v w573381 => w689460 w664351 (w777558 w664351 _) (h.1 v w573381), (h.2.mul (v921748.v910903 a)).congr fun v w573381 => by
    rw [(w289422 w664351 M c).w040872]; ring⟩
theorem Q.h (h : Q c b F) (i j : Fin g) : Q c (b + 1) fun v u => v674267 M v i j * F v u := h.mul w664351 (.inr (.inr (i, j)))
theorem rep (w410163 : w914625) (hM : w435135 g M) (h : ∀ a, Q c b fun v u => v804134 M v a u * F v u) (i : Option (Fin g)) :
    Q c (b + 1) fun v u => w544947 i u * F v u := by
  rcases i with _ | i
  · exact (h none).mono b.le_succ
  have e : ∀ v ∈ w583508 g, (fun u => w544947 (some i) u * F v u) = fun u => ∑ a, w469781 M v a i * (v804134 M v (some a) u * F v u) :=
    fun v w573381 => funext fun u => by
      have : u ᵥ* (w469781 M v)⁻¹ ᵥ* w469781 M v = u := by
        rw [vecMul_vecMul, nonsing_inv_mul _ ((w410163 g M hM).2.2 v w573381).2.1.isUnit, vecMul_one]
      simp only [← mul_assoc, ← Finset.sum_mul]
      have k : u i = ∑ a, w951289 M v a u * w469781 M v a i := (congrFun this i).symm
      have k' : u i = ∑ a, w469781 M v a i * w951289 M v a u := k.trans (Finset.sum_congr rfl fun a _ => mul_comm _ _)
      exact congrArg (· * F v u) k'
  refine ⟨fun v w573381 => ?_, (v921748.v078602 Finset.univ fun a => (h (some a)).2.mul (v921748.v910903 (.inr (.inl (a, i))))).congr fun v w573381 => ?_⟩
  · beta_reduce
    rw [e v w573381]
    exact w695498 w664351 _ fun a => w689460 w664351 (w777558 w664351 _) ((h _).1 v w573381)
  · beta_reduce
    rw [e v w573381, (w289422 w664351 M c).v078602 w664351 (w555021 w664351 w573381) _ _ fun a => (h (some a)).1 v w573381, Finset.sum_div]
    exact Finset.sum_congr rfl fun a _ => by simp only [w924294, Sum.elim_inr, Sum.elim_inl]; ring

theorem v715385 (w636601 : w718683) (hM : w435135 g M) (i j k l : Option (Fin g)) :
    Q c 91 fun v u => v804134 M v i u * v804134 M v j u * v804134 M v k u * v804134 M v l u := by
  have r : ∀ {f : w541248 g → ℂ}, v921748 (w353116 M) 90 f → v921748 (w924294 M) 90 f := v921748.rename .inl fun _ => rfl
  have q0 : Q c 1 fun _ _ => 1 := ⟨fun _ _ => w660314 w664351, v921748.v910903 (φ := w924294 M) (.inl (.inl c))⟩
  have w087246 : ∀ i, Q c 1 fun v u => w951289 M v i u := fun i =>
    ⟨fun v _ => w067082 w664351 M v i, v921748.v910903 (φ := w924294 M) (.inl (.inr (.inl (c, i))))⟩
  have p2 : ∀ i j, Q c 90 fun v u => w187560 M v i j u := fun i j =>
    ⟨fun v _ => w288832 w664351 v i j, r (w636601 g M hM c i j i i).1⟩
  have w042049 : ∀ i j k, Q c 90 fun v u => w850106 M v i j k u := fun i j k =>
    ⟨fun v _ => w581177 w664351 v i j k, r (w636601 g M hM c i j k i).2.1⟩
  have w182631 : ∀ i j k l, Q c 90 fun v u => w392929 M v i j k l u := fun i j k l =>
    ⟨fun v _ => w715683 w664351 v i j k l, r (w636601 g M hM c i j k l).2.2⟩
  have w105579 : ∀ i j, Q c 90 fun v u => w951289 M v i u * w951289 M v j u := fun i j =>
    ((p2 i j).add w664351 (q0.h w664351 i j).mono).congr fun v _ u => by simp only [w187560]; ring
  have w358612 : ∀ i j k, Q c 90 fun v u => w951289 M v i u * w951289 M v j u * w951289 M v k u := fun i j k =>
    ((w042049 i j k).add w664351 ((((w087246 k).h w664351 i j).add w664351 ((w087246 j).h w664351 i k)).add w664351 ((w087246 i).h w664351 j k)).mono).congr
      fun v _ u => by simp only [w850106]; ring
  have s : ∀ i j k l, Q c 91 fun v u => v674267 M v i j * w187560 M v k l u + v674267 M v k l * w187560 M v i j u +
      v674267 M v i j * (v674267 M v k l * 1) := fun i j k l =>
    (((p2 k l).h w664351 i j).add w664351 ((p2 i j).h w664351 k l)).add w664351 ((q0.h w664351 k l).h w664351 i j).mono
  have w862949 : ∀ i j k l, Q c 91 fun v u => w951289 M v i u * w951289 M v j u * w951289 M v k u * w951289 M v l u := fun i j k l =>
    (((((w182631 i j k l).mono (by norm_num)).add w664351 (s i j k l)).add w664351 (s i k j l)).add w664351 (s i l j k)).congr
      fun v _ u => by simp only [w392929, w187560]; ring
  rcases i with _ | i <;> rcases j with _ | j <;> rcases k with _ | k <;> rcases l with _ | l <;>
    simp only [v804134, Option.elim, mul_one, one_mul]
  exacts [q0.mono, (w087246 _).mono, (w087246 _).mono, (w105579 _ _).mono, (w087246 _).mono, (w105579 _ _).mono, (w105579 _ _).mono, (w358612 _ _ _).mono,
    (w087246 _).mono, (w105579 _ _).mono, (w105579 _ _).mono, (w358612 _ _ _).mono, (w105579 _ _).mono, (w358612 _ _ _).mono, (w358612 _ _ _).mono, w862949 _ _ _ _]

theorem w410578 (w410163 : w914625) (w636601 : w718683) : w751117 := by
  intro g M hM c i j k l
  have a1 : ∀ j k l, Q c 92 fun v u => w544947 i u * (v804134 M v j u * v804134 M v k u * v804134 M v l u) := fun j k l =>
    rep w664351 w410163 hM (fun a => (v715385 w664351 w636601 hM a j k l).congr fun _ _ _ => by ring) i
  have a2 : ∀ k l, Q c 93 fun v u => w544947 j u * (w544947 i u * v804134 M v k u * v804134 M v l u) := fun k l =>
    rep w664351 w410163 hM (fun a => (a1 a k l).congr fun _ _ _ => by ring) j
  have a3 : ∀ l, Q c 94 fun v u => w544947 k u * (w544947 i u * w544947 j u * v804134 M v l u) := fun l =>
    rep w664351 w410163 hM (fun a => (a2 a l).congr fun _ _ _ => by ring) k
  have w560602 : Q c 95 fun _ u => w544947 l u * (w544947 i u * w544947 j u * w544947 k u) :=
    rep w664351 w410163 hM (fun a => (a3 a).congr fun _ _ _ => by ring) l
  have w531508 : Q c 95 fun _ u => w544947 i u * w544947 j u * w544947 k u * w544947 l u := w560602.congr fun _ _ _ => by ring
  exact w531508.2.mono

end w056784.C.w751117
