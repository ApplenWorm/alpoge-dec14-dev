import P.M17472
import P.M47081
import P.M87729

set_option autoImplicit false
noncomputable section
namespace w399838.w424436.w542701
open w581521 w581521.L w581521.w933418.w959494 Matrix Submodule Set w399838.w060607
open w581521.LT.A (v083616)
open w399838.K.v783589 (w085240 w397363 w153067 w303121)
open w399838.K (w975141 w219439 w779472 w402775 o097893 w349825)
variable {F G : Sc} {R n m : ℕ} {U V : w508236 n}

theorem w387571 {x : w295602 n ℚ} (h : w734571 R x) : w734571 R (v083616 x) := fun i => w174985 (Rat.castHom ℂ) (h i)
theorem v236714 {q : ℚ} (h : w123946 R q) : ∃ a : ℤ, R.factorial * q = a ∧ |a| ≤ (R.factorial * R : ℕ) :=
  w185195 ((w085240 R q (w174985 (Rat.castHom ℂ) h)).2.2.2.2.2.2 q rfl)
theorem toc (h : w496833 R U) : v015092 U ≤ span ℂ {x ∈ v015092 U | w734571 R x} :=
  (w933982 h).trans (span_mono (by rintro _ ⟨x, p, rfl⟩; exact ⟨w783293.2 p.1, w387571 p.2⟩))
theorem w551806 (h : w496833 R U) : w234091.w591806 U (R.factorial * R) := w882860 h R.factorial_pos fun _ p i => v236714 (p i)
section
variable (g : w265480 F) (b : w524132 R)
include g b
theorem v414535 : R.factorial ≤ F R := (o097893 (w975141 b) _ 9).trans (g.le R)
theorem v725549 : R.factorial * R ≤ F R := (o097893 (w975141 b) _ 9).trans (g.le R)
theorem w207706 : R * (R.factorial * R) ≤ F R := (o097893 (w975141 b) _ 9).trans (g.le R)
variable (l : n ≤ R)
include l
theorem w091254 {T : Set (w295602 n ℂ)} (t : ∀ l ∈ T, w734571 R l) (h : ∀ x, x ∈ U ↔ ∀ l ∈ T, l ⬝ᵥ v083616 x = 0) : w496833 (F R) U := by
  refine (w680848 fun x p i => (w153067 (Fin n) R T b ((Fintype.card_fin n).trans_le l) fun l p => w105967.2 (t l p)).1 x ((h x).1 p) i).trans
    (span_mono fun x p => ⟨(h x).2 p.1, fun i => w758391 ?_ (w476376 g R (k := 1))⟩)
  obtain ⟨u, v⟩ := p.2 i
  rw [← Rat.coe_int_num_of_den_eq_one u] at v ⊢
  exact w511838 (by exact_mod_cast v) ((w583709 b).trans (w214441 1 R))
theorem w282571 {T : Set (w295602 n ℚ)} (t : ∀ l ∈ T, w734571 R l) (h : ∀ x, x ∈ U ↔ ∀ l ∈ T, l ⬝ᵥ x = 0) : w496833 (F R) U :=
  w091254 g b l (T := v083616 '' T) (forall_mem_image.2 fun l p => w387571 (t l p)) fun x => by
    simp only [h, forall_mem_image, w775092, Rat.cast_eq_zero]
theorem v036057 (h : v015092 U ≤ span ℂ {x ∈ v015092 U | w734571 R x}) : ∃ T : Set (w295602 n ℂ), (∀ l ∈ T, w734571 (F R) l) ∧ ∀ x, x ∈ U ↔ ∀ l ∈ T, l ⬝ᵥ v083616 x = 0 := by
  have := ((v957874 g.le R (Fin n) {x ∈ v015092 U | w734571 R x} (of fun x => x.1) 0 ⊤ b ((Fintype.card_fin n).trans_le l) (fun x => x.2.2)
    fun _ => w031921 (w583709 b)).1 fun _ => ⟨trivial, fun _ => trivial⟩).1
  refine ⟨_, ?_, w181772 (fun _ => And.left) h ?_ fun l p => this l (funext fun s => p s.1 s.2)⟩
  exacts [fun _ p => p.2.1, fun l p s q => congrFun p.1 ⟨s, q⟩]
theorem w475913 (h : v015092 U ≤ span ℂ {x ∈ v015092 U | w734571 R x}) : w496833 (F (F R)) U :=
  let ⟨_, t, k⟩ := v036057 g b l h; w091254 g (w774495 g b) (l.trans (w389279 g R)) t k
theorem v467638 (h : w496833 R U) (h' : w496833 R V) : w496833 (F (F R)) (U ⊓ V) :=
  let ⟨T, t, k⟩ := v036057 g b l (toc h); let ⟨T', t', k'⟩ := v036057 g b l (toc h')
  w091254 g (w774495 g b) (l.trans (w389279 g R)) (T := T ∪ T') (fun l p => p.elim (t l) (t' l)) fun x => by rw [mem_inf, k, k', forall_mem_union]
variable {C : Fin n → Matrix (Fin n) (Fin n) ℂ} (c : ∀ i, w943200 R (C i))
include c
set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 200000 in
theorem w931225 {a} (h : {a | a ^ 3 = -a ∧ ∀ x : Fin n → ℂ, a * ∑ i, x i • C i = (∑ i, x i • C i) * a}.Countable)
    (p : a ^ 3 = -a ∧ ∀ x : Fin n → ℂ, a * ∑ i, x i • C i = (∑ i, x i • C i) * a) : w943200 (F^[5] R) a := by
  have := w399838.K.w126738.w975141 w303121 b
  have : w219439 (w975141 b) n 0 := ⟨l⟩
  have : w779472 ℂ (w975141 b) C 0 := ⟨fun y => c y.1 y.2.1 y.2.2.1⟩
  have d : w671894 (A 40 R) fun a : Matrix (Fin n) (Fin n) ℂ => a ^ 3 = -a ∧ ∀ x : Fin n → ℂ, a * ∑ i, x i • C i = (∑ i, x i • C i) * a := w402775 (w975141 b) 40
  exact fun i j => w758391 (v436134.w361913 (b.trans (w214441 40 R)) (o097893 (w975141 b) _ 40) d h p (i, j, ())) ((w400815 3 40 R).le.trans (w349825 g (by omega) R))
set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 200000 in
theorem w643113 (l' : m ≤ R) {u : Fin m → Fin n → ℂ} (k : ∀ i, w734571 R (u i)) {x}
    (h : {x : Fin n → ℂ | (∃ s : Fin m → ℂ, ∑ k, s k • u k = x) ∧ (∑ i, x i • C i) ^ 3 = -∑ i, x i • C i}.Countable)
    (p : (∃ s : Fin m → ℂ, ∑ k, s k • u k = x) ∧ (∑ i, x i • C i) ^ 3 = -∑ i, x i • C i) : w734571 (F^[5] R) x := by
  have := w399838.K.w126738.w975141 w303121 b
  have : w219439 (w975141 b) n 0 := ⟨l⟩
  have : w219439 (w975141 b) m 0 := ⟨l'⟩
  have : w779472 ℂ (w975141 b) C 0 := ⟨fun y => c y.1 y.2.1 y.2.2.1⟩
  have : w779472 ℂ (w975141 b) u 0 := ⟨fun y => k y.1 y.2.1⟩
  have d : w671894 (A 40 R) fun x : Fin n → ℂ => (∃ s : Fin m → ℂ, ∑ k, s k • u k = x) ∧ (∑ i, x i • C i) ^ 3 = -∑ i, x i • C i := w402775 (w975141 b) 40
  exact fun i => w758391 (v436134.w361913 (b.trans (w214441 40 R)) (o097893 (w975141 b) _ 40) d h p (i, ())) ((w400815 3 40 R).le.trans (w349825 g (by omega) R))
end
section
variable {D : w063846} {U : w508236 D.n} (g : w265480 F) (s : w812906 R D.L)
include s
theorem w105508 {K : Type} [CommRing K] (i) : w943200 R ((D.L.c i).map (Int.cast : ℤ → K)) := fun j k => w511838 (s.2.2 i j k) (w583709 s.1)
include g
theorem w122134 {K : Type} [CommRing K] : w943200 (F (F R)) (w825663 D.L K) := fun i j => w174985 (Int.castRingHom K)
  (w339864 g (w774495 g s.1) (((Finset.card_fin _).trans_le s.2.1).trans (w389279 g R)) fun k _ =>
    w047662 g s.1 ((Fintype.card_fin _).trans_le s.2.1) (w105508 (K := ℤ) s i) (w105508 s j) k k)
theorem v714870 (h : ∀ x, ∀ z ∈ U, ad D.L ℚ x *ᵥ z ∈ U) : w496833 (F^[7] R) U := by
  obtain ⟨a, p, q, r⟩ := w001567 h
  have := w931225 g s.1 s.2.1 (w105508 s) (w295311 D) p
  exact w475913 g (w244288 g s.1 5) (s.2.1.trans (up g R 0 5)) (r.trans (span_mono (forall_mem_range.2 fun j => ⟨q j, (this · j)⟩)))
theorem w626749 {y} (h : D.w296332 y) (k : w734571 R y) : w496833 (F (F R)) (D.v804134 y) := by
  obtain ⟨W, p, q⟩ := w814064 h
  have w : w496833 (F R) W := w091254 g s.1 s.2.1 (T := {v337716 y}) (forall_eq.2 fun i => w174985 Complex.ofRealHom (k i)) fun l => (p l).trans (by simp)
  exact w282571 g (w774495 g s.1) (s.2.1.trans (w389279 g R)) (T := {x ∈ W | w734571 (F R) x}) (fun _ => And.right) fun x =>
    (q x).trans ⟨fun a l c => a l c.1, fun a l c => w775305 a (w c)⟩
variable (h : w496833 R U)
include h
theorem w553315 (c : U ≤ D.w481399 U) {x} (p : x ∈ v015092 U) (q : ad D.L ℂ x ^ 3 = -ad D.L ℂ x) : w734571 (F^[5] R) x := by
  obtain ⟨m, l, u, k, e⟩ := w272018 (toc h)
  exact w643113 g s.1 s.2.1 (w105508 s) (l.trans s.2.1) k ((w221819 c).mono fun x a => And.intro ((e x).1 a.1) a.2) (And.intro ((e x).2 p) q)
theorem w884977 : w496833 (F (F R)) (D.w481399 U) :=
  w282571 g (w774495 g s.1) (s.2.1.trans (w389279 g R)) (by rintro _ ⟨x, p, i, rfl⟩; exact w747043 g s p.2 i) (w838864 (fun _ => And.left) h)
theorem w739747 : w496833 (F (F R)) (D.w107538 U) := w910817 h fun x p z q => subset_span ⟨subset_span ⟨x, p.1, z, q.1, rfl⟩, w036493 g s p.2 q.2⟩
theorem w502921 {N} (d : D.v699124 U N) : D.v699124 U (F^[4] R).factorial := (w773418 (Nat.factorial_pos _)).2 fun i => by
  obtain ⟨T, t, k⟩ := v036057 g s.1 s.2.1 (toc h)
  obtain ⟨z, p, -⟩ := (w773418 d.1).1 d i
  have e := v956908 k (fun _ => And.left) h i
  have c := (Fintype.card_fin _).trans_le s.2.1
  have v : ∀ x : {x ∈ U | w734571 R x}, w734571 (F^[3] R) (v083616 (w825663 D.L ℚ *ᵥ x)) := fun x =>
    w387571 (w931953 g (w244288 g s.1 2) (c.trans (up g R 0 2)) (w122134 g s) (x.2.2.mono (up g R 0 2)))
  obtain ⟨w, a, o⟩ := (v957874 g.le (F^[3] R) _ _ _ _ ⊤ (w244288 g s.1 3) (c.trans (up g R 0 3)) (by
    rintro (l | x); exacts [(t l l.2).mono (up g R 1 3), v x]) (by rintro (l | x); exacts [w031921 (w583709 (w244288 g s.1 3)), v x i])).2 z ((e z).2 p)
  exact ⟨w, (e w).1 a, fun j => (v236714 (o j)).imp fun _ => And.left⟩
end
variable (h : w961495 F G)
include h
theorem w833695 : w744042 G := fun D R U V s => have g := h.1
  ⟨fun a => (w475913 g s.1 s.2.1 a).mono (h.v858917 R 2), fun a => (v714870 g s a).mono (h.v858917 R 7), fun _ a b => (w626749 g s a b).mono (h.v858917 R 2), fun a =>
    ⟨fun b => (v467638 g s.1 s.2.1 a b).mono (h.v858917 R 2), (w884977 g s a).mono (h.v858917 R 2), (w739747 g s a).mono (h.v858917 R 2),
      fun _ d => ⟨_, (v414535 g (w244288 g s.1 4)).trans (h.v858917 R 5), w502921 g s a d⟩, fun _ p c i => w758391 (w661304 Complex.ofRealHom Complex.ofReal_injective
        (w553315 g s a c (w581521.LT.A.w021289.2 p.2.2) (w778835 p.1) i)) (h.v858917 R 5), let ⟨m, φ, r, b, e⟩ := v609327 (w551806 a)
      ⟨m, φ, r, fun i j => w511838 (K := ℤ) ((b i j).trans (Int.ofNat_le.2 (((Nat.mul_le_mul_right _ s.2.1).trans (w207706 g s.1)).trans (h.v858917 R 1))))
        ((w583709 s.1).trans (h.v858917 R 0)), e⟩⟩⟩
theorem w982200 : w245322 G := fun _ R _ s a c _ p q => (w553315 h.1 s a c p q).mono (h.v858917 R 5)
theorem w395834 : w864606 G := fun R _ _ b _ => ⟨fun a => (w551806 a).trans (span_mono fun _ ⟨p, z, e, k⟩ => ⟨p, z, e, fun i =>
    (k i).trans (Int.ofNat_le.2 ((v725549 h.1 b).trans (h.v858917 R 1)))⟩),
  fun a => le_trans a (span_mono (by rintro _ ⟨p, z, rfl, k⟩; exact ⟨p, fun i => w511838 (k i) (w583709 b)⟩))⟩
theorem v072991 : w228005 G := fun R σ _ S b c s => by
  have g := h.1
  obtain ⟨f, k, -⟩ := w397363 R {z | w123946 R z} b fun _ => id
  obtain ⟨m, l, u, p, i, q⟩ := w002935 f s
  have : w219439 (w975141 b) {z : ℂ | w123946 R z}.ncard 1 := ⟨k⟩
  have : w219439 (w975141 b) (Fintype.card σ) 0 := ⟨c⟩
  replace l : m ≤ F R := l.trans ((o097893 (w975141 b) _ 9).trans (g.le R))
  obtain ⟨t, a, j, e⟩ := w784352 (S := S) i (fun k => subset_span (p k)) (F (F R)).factorial_pos fun x o => by
    obtain ⟨z, r⟩ := q x o
    obtain ⟨w, r', v⟩ := (v957874 g.le (F R) (Fin m) σ (of u)ᵀ x ⊤ (w774495 g b) ((Fintype.card_fin m).trans_le l)
      (fun i k => w758391 (s _ (p k) i) (w389279 g R)) ((s x o).mono (w389279 g R))).2 z ((v481252 u z).trans r)
    exact ⟨w, (v481252 u w).symm.trans r', fun k => (v236714 (v k)).imp fun _ => And.left⟩
  obtain ⟨β, w⟩ := w503832 j e
  have d : ((F (F R)).factorial : ℤ) ≤ (F^[3] R : ℕ) := Int.ofNat_le.2 (v414535 g (w244288 g b 2))
  refine ⟨m, l.trans (h.v858917 R 1), β, fun j => ?_⟩
  have w462446 := w244288 g b 3
  have v := fun k => w063907 g w462446 (w511838 (K := ℚ) ((a j k).trans d) (w583709 w462446))
    (w128281 (w511838 (K := ℚ) (c := ((F (F R)).factorial : ℕ)) ((Nat.abs_cast _).trans_le d) (w583709 w462446)))
  simp only [Int.cast_natCast] at v
  have z := w931953 g (w774495 g w462446) (M := (of u)ᵀ) (((Fintype.card_fin m).trans_le l).trans (up g R 1 4))
    (fun i k => w758391 (s _ (p k) i) (up g R 0 4)) (w387571 v)
  rw [w, ← v481252]
  exact z.mono (h.v858917 R 5)

end w399838.w424436.w542701
