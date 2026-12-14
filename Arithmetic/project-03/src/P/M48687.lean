module
public import P.M38509
public import P.M88576
public import P.M38398
public import P.M21029
public import P.M22364
public import P.M18667
public import P.M22588
public import P.M72944
public import P.M55831
public import P.M79316
public import P.M47880
public import P.M26198
public import P.M52458
public import P.M62835
public import P.M23802
public import P.M66946
public import P.M11102
public import P.M38684
public import P.M68786
public import P.M45926
public import P.M50041
public import P.M23597
public import P.M45540
public import P.M02406
public import P.M99562
public import P.M11434
public import P.M29651
public import P.M86584
public import P.M14934
public import P.M74560
public import P.M46085
public import P.M29144
public import P.M55587
public import P.M08399
public import P.M09757
public import P.M97467
public import P.M98213
public import P.M31919
public import P.M75957
public import P.M83627

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField

theorem w280771 {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hQ : w243343 A) : w607082 (w524820 A) :=
  w147813 hQ w777965 w191234 w786727
    w275467 w919407

theorem w197091 {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hQ : w243343 A) : w790407 :=
  fun n d t => ⟨_, w280771 hQ n d t⟩

theorem w805036 (h : w780551) : w006445 := by
  obtain ⟨A, hA, hW⟩ := h
  exact ⟨_, w267282 A hA, w280771 hW⟩

theorem w895818 {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hQ : w243343 A) :
    w431137 (w541713 A) :=
  w087181 hQ w554588 w285247 w307457
    w029211 w919407

theorem w872144 {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hQ : w243343 A) : w843754 :=
  fun n d t => ⟨_, w895818 hQ n d t⟩

theorem w627945 (h : w780551) : w205257 := by
  obtain ⟨A, hA, hW⟩ := h
  exact ⟨_, w683116 A hA, w895818 hW⟩

theorem w784714 {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hQ : w243343 A) :
    w478865 (w565546 (w524820 A)) :=
  w049181 (w280771 hQ) w785488 w268359
    w647699 w620279 w064290
    w664691 w919407

theorem w093740 {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hQ : w243343 A) : w540142 :=
  fun k d t => ⟨_, w784714 hQ k d t⟩

theorem w856212 (h : w780551) : w875651 := by
  obtain ⟨A, hA, hW⟩ := h
  exact ⟨_, w108950 _ (w267282 A hA), w784714 hW⟩

theorem w824191 {A : ℕ → ℕ → ℕ → ℕ} (hS : w634511 A) :
    w518217 (w645805 A) :=
  w972596 hS w797762 w021305 w650896
    w645750

theorem w149787 {A : ℕ → ℕ → ℕ → ℕ} (hS : w634511 A)
    (hU : w122777) (h1 : w902394) : w576968 (w506506 (w645805 A)) :=
  w671007 (w824191 hS) hU h1 w919407
    w645750

theorem w716351 {A : ℕ → ℕ → ℕ → ℕ} (hS : w634511 A)
    (hU : w122777) (h1 : w902394) : w296925 :=
  fun n d => ⟨_, w149787 hS hU h1 n d⟩

theorem w375573 (h : w153412) (hU : w122777) (h1 : w902394) :
    w939630 := by
  obtain ⟨A, hA, hW⟩ := h
  exact ⟨_, (w652888 _ (w552131 A hA)).1, w149787 hW hU h1⟩

theorem w928785 {A : ℕ → ℕ → ℕ → ℕ} (hS : w634511 A)
    (w512847 : w430728) (h2 : w418874) : w780637 (w616419 (w645805 A)) :=
  w555405 (w824191 hS) w512847 h2

theorem w471903 {A : ℕ → ℕ → ℕ → ℕ} (hS : w634511 A)
    (w512847 : w430728) (h2 : w418874) : w117711 :=
  fun n => ⟨_, w928785 hS w512847 h2 n⟩

theorem w025419 (h : w153412) (w512847 : w430728) (h2 : w418874) :
    w793161 := by
  obtain ⟨A, hA, hW⟩ := h
  exact ⟨_, (w652888 _ (w552131 A hA)).2, w928785 hW w512847 h2⟩

theorem w335007 {A : ℕ → ℕ → ℕ → ℕ} (hS : w634511 A)
    (w512847 : w430728) (h2 : w418874) (n t : ℕ) (hn : 2 ≤ n) :
    w387988.w729694 (n + 1) ((n.choose 2 : ℝ) + 1 / ((t : ℝ) + 1)) (Real.exp (w645805 A n 1 t)) :=
  w658676 (w824191 hS) w512847 h2 n t hn

theorem w530238 : w937159 := w111550

theorem w952266 {A : ℕ → ℕ → ℕ → ℕ} (hS : w634511 A) :
    w955737 (w710467 (w645805 A) w331184) :=
  w781877 (w662029 (w824191 hS)
      w959119 w103222) w011300
    w750351 w450239 w480583 w919407

theorem w754758 {A : ℕ → ℕ → ℕ → ℕ} (hS : w634511 A) : w544365 :=
  fun n e d => ⟨_, w952266 hS n e d⟩

private theorem w383364 (x m : ℕ) :
    x ^ m = Nat.rec (motive := fun _ => ℕ) 1 (fun _ acc => acc * x) m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, ih]

private theorem w889276 {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Computable f)
    (hg : Computable g) : Computable fun a => f a ^ g a := by
  have w424931 : Computable fun x : α × ℕ × ℕ => x.2.2 * f x.1 :=
    Primrec.nat_mul.to_comp.comp (Computable.snd.comp Computable.snd) (hf.comp Computable.fst)
  exact (Computable.nat_rec hg (Computable.const 1) w424931.to₂).of_eq fun a => (w383364 (f a) (g a)).symm

theorem w409282 : Computable w331184 := by
  have w911673 : Computable fun d : ℕ => 6 ^ d := w889276 (Computable.const 6) Computable.id
  have hb : Computable fun d : ℕ => 2 * 6 ^ d + 1 :=
    Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 2) w911673) (Computable.const 1)
  have hp : Computable fun d : ℕ => (2 * 6 ^ d + 1) ^ (d + 1) := w889276 hb Primrec.succ.to_comp
  have hc : Computable w015312 :=
    (Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp Computable.id hp) (Computable.const 1)).of_eq
      fun d => rfl
  exact (Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.id) hc).of_eq
    fun d => rfl

theorem w076383 (h : w153412) : w282513 := by
  obtain ⟨A, hA, hW⟩ := h
  exact ⟨_, w064232 _ w331184 (w552131 A hA) w409282,
    w952266 hW⟩

theorem w614173 {A : ℕ → ℕ → ℕ → ℕ} (hS : w634511 A) :
    w988311 (w012210 (w645805 A)) :=
  w120426 (w824191 hS) w241613 w919407

theorem w431762 {A : ℕ → ℕ → ℕ → ℕ} (hS : w634511 A) : w397018 :=
  fun n d t hn => ⟨_, w614173 hS n d t hn⟩

theorem w280566 (h : w153412) : w430800 := by
  obtain ⟨A, hA, hW⟩ := h
  exact w620935 ⟨_, w552131 A hA, w824191 hW⟩
    w241613 w919407

end w439130.v447140.v804606
