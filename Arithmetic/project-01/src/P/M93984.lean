import P.M43545
import P.M89221
import P.M24717

noncomputable section

open MvPolynomial NumberField IsDedekindDomain w341306 IntermediateField

namespace w675311.B

def w519087 : Prop := ∀ (K Ω R : Type) [Field K] [CharZero K] [Field Ω] [Field R] [Algebra K Ω] [IsAlgClosure K Ω]
  [Algebra Ω R] [Algebra K R] [IsScalarTower K Ω R] (T : Set K) (𝓕 : Set (IntermediateField K R)), v452669 K → T.Finite →
  Finite (R ≃ₐ[Ω] R) → (∀ W ∈ 𝓕, w803620.v021549 K W ∧ w803620.v775441 K W ∧ adjoin Ω (W : Set R) = ⊤) →
  (∀ W ∈ 𝓕, ∀ W' ∈ 𝓕, ∀ (O : ValuationSubring Ω) (σ : Ω ≃ₐ[K] Ω) (α β : R ≃+* R), (∀ t ∈ T, algebraMap K Ω t ∈ O) →
    w827422 O σ → (∀ c, α (algebraMap Ω R c) = algebraMap Ω R (σ c) ∧ β (algebraMap Ω R c) = algebraMap Ω R (σ c)) →
    (∀ w ∈ W, α w = w) → (∀ w ∈ W', β w = w) → α = β) → 𝓕.Finite

def w549286 {N : ℕ} {K R : Type} [Field K] [Field R] [Algebra K R] {O : ValuationSubring K} (π : O) (J : Ideal (v288669 N O))
    (x : Fin N → R) (V : ValuationSubring R) : Prop := IsDiscreteValuationRing V ∧ w803620.w369767 V (algebraMap K R π) ∧
  (∀ (f : v288669 N O) (m : ℕ) l, f.IsHomogeneous m → aeval x (map O.subtype f) / x l ^ m ∈ V ∧
    (V.valuation (aeval x (map O.subtype f) / x l ^ m) < 1 ↔ f ∈ v609327 (J ⊔ Ideal.span {C π}))) ∧
  ∀ w ∈ V, ∃ (f g : v288669 N O) (m : ℕ), f.IsHomogeneous m ∧ g.IsHomogeneous m ∧ g ∉ v609327 (J ⊔ Ideal.span {C π}) ∧
    w = aeval x (map O.subtype f) / aeval x (map O.subtype g)

def w360508 (Q : ∀ (N _n : ℕ) (K R : Type) [Field K] [Field R] [Algebra K R] (O : ValuationSubring K) (_ : O)
    (_ : Ideal (v288669 N O)) (_ : Fin N → R), Prop) : Prop := ∀ (N n d : ℕ) (K R : Type) [Field K] [CharZero K] [Field R]
  [Algebra K R] (O : ValuationSubring K) (π : O) (I : Ideal (v288669 N K)) (x : Fin N → R), IsDiscreteValuationRing O →
    Irreducible π → w887255 n d 0 0 I → w403748.w755449 n (I.comap (map O.subtype)) → w785506.w199692 I x →
      Q N n K R O π (I.comap (map O.subtype)) x

def w599392 : Prop := w360508 fun _ _ _ _ _ _ _ _ π J x => ∃ V, w549286 π J x V

def w807706 {n : ℕ} {K R : Type} [Field K] [Field R] [Algebra K R] (O : ValuationSubring K) (V : ValuationSubring R)
    (D : Fin n → Derivation K R R) : Prop := ∃ ρ : R, ρ ≠ 0 ∧
  (∀ u : Fin n → R, (∀ i, u i ∈ V) → V.valuation (w740347.w196953.J.w707046 D u) ≤ V.valuation ρ) ∧ ∀ m g, w803620.w161820 D m (fun _ => 1) g →
    V.valuation g ≤ V.valuation ρ ^ m → ∀ V' : ValuationSubring R, (∀ c ∈ O, algebraMap K R c ∈ V') → w803620.w588642 D V' m g 1

def w280273 : Prop := w360508 fun _ n K R _ _ _ O π J x => ∀ V (y : Fin n → R) (D : Fin n → Derivation K R R),
  w549286 π J x V → w803620.w387038 y D → w807706 O V D

def w520513 : Prop := w360508 fun N n K R _ _ _ O π J x => ∀ (d' : ℕ) (I' : Ideal (v288669 N K)) (x' : Fin N → R) V V',
  w887255 n d' 0 0 I' → w403748.w755449 n (I'.comap (map O.subtype)) → w785506.w199692 I' x' →
  Algebra.trdeg K R = n → GT.w909576 K R → w549286 π J x V → w549286 π (I'.comap (map O.subtype)) x' V' → V = V'

def w976624 : Prop := ∀ (R : Type) [Field R] (V : ValuationSubring R) (π : R) (γ : R ≃+* R) (e : ℕ),
  IsDiscreteValuationRing V → w803620.w369767 V π → γ π = π → w827422 V γ → γ ^ e = 1 → V.valuation (e : R) = 1 → γ = 1

def w361752 : Prop := ∀ (N n d : ℕ) (K Ω R : Type) [Field K] [NumberField K] [Field Ω] [Field R] [Algebra K Ω]
  [IsAlgClosure K Ω] [Algebra Ω R] [Finite (R ≃ₐ[Ω] R)] (S : Finset (HeightOneSpectrum (𝓞 K))) (I I' : Ideal (v288669 N K))
  (x x' : Fin N → R) (O : ValuationSubring Ω) (σ : Ω ≃ₐ[K] Ω) (α β : R ≃+* R), w785506.v407544 n d S I →
  w785506.v407544 n d S I' → w785506.w199692 (I.map (map (algebraMap K Ω))) x →
  w785506.w199692 (I'.map (map (algebraMap K Ω))) x' →
  O.valuation ((Nat.card (R ≃ₐ[Ω] R) * ∏ w ∈ S, Ideal.absNorm w.asIdeal : ℕ) : Ω) = 1 → w827422 O σ →
  (∀ c, α (algebraMap Ω R c) = algebraMap Ω R (σ c) ∧ β (algebraMap Ω R c) = algebraMap Ω R (σ c)) →
  (∀ i j, α (x i / x j) = x i / x j ∧ β (x' i / x' j) = x' i / x' j) → α = β

structure w639336 : Prop extends v119115, w005902 where
  w499379 : w750543
  rings : w062003
  product : v983624
  root : v375591
  w855850 : w559781
  w849105 : w321855
  w747954 : w826678
  resolve : w412276
  w018069 : w712523
  w060711 : w963489
  w945307 : w605869
  w378954 : w742713
  w038961 : w727392
  bounded : v992012
  w759409 : w329409
  w658212 : w766147
  w825378 : w062374
  w472916 : w613649
  w312974 : w905897
  w044104 : w568348
  w580401 : w934338
  w980631 : w158179
  w672046 : w420539
  w151587 : w518864
  w911034 : w932813
  glue : w341306.w198344
  w237596 : w341306.w840555
  w727006 : W.v602443
  cut : W.v468098
  w624103 : W.w640844
  order : W.Order
  w679176 : W.w177987
  eta : w803620.w584885
  w420516 : w803620.w494866
  w107538 : w803620.w951829
  w410916 : w803620.w872263
  sub : w803620.w456900
  down : w803620.w825979
  w977397 : w803620.v893965.v310521
  w151085 : ∀ (k K : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field K] [Algebra k K], GT.w909576 k K →
    Finite (K ≃ₐ[k] K)

structure w682810 : Prop where
  w906183 : w639336 → w617922
  w617421 : w639336 → w617922 → w094564
  w947356 : w639336 → w900295
  w190369 : w639336 → w727812
  w253090 : w639336 → w728145
  w056050 : w639336 → w766228
  dom : w639336 → v441415
  w025974 : w639336 → v441415 → w183804
  w514768 : w639336 → w451000
  w905253 : w639336 → w539223
  w959988 : w639336 → w539223 → w891814
  w872917 : w639336 → w352521 → w094564 → w900295 → w727812 → w728145 → w766228 → w183804 → w451000 → w539223 → w869626
  w174025 : w639336 → w451000 → w891814 → w869626 → w470504
  spec : w639336 → Spec
  drop : w639336 → Spec → v717220
  descend : w639336 → w353198
  w265185 : w639336 → v717220 → w353198 → w545488
  w354605 : w639336 → v717220 → w260089
  w736900 : w639336 → w451000 → w470504 → w260089 → w884158
  adapt : w639336 → w174305
  w404988 : w639336 → w174305 → v160468
  w386176 : w639336 → v160468 → v517067
  w636743 : w639336 → w848932
  w798475 : w639336 → w451000 → Spec → v717220 → w353198 → w545488 → w884158 → v517067 → w668506 → w848932 → w557887
  w794167 : w639336 → w141468 → w810365
  w697836 : w639336 → w632873
  w689634 : w639336 → w737261
  w181810 : w639336 → w744221
  w910845 : w639336 → w737261 → w744221 → w067941
  w585889 : w639336 → w737261 → w067941 → w371781
  w251863 : w639336 → w113691
  w002901 : w639336 → w234124
  w954202 : w639336 → w737261 → w113691 → w234124 → w929434
  w437493 : w639336 → w451000 → w557887 → w138530 → w737261 → w371781 → w929434 → w673136
  w215430 : w639336 → w318387
  w671979 : w639336 → w737261 → w744221 → w318387 → w921217
  w408426 : w639336 → w673136 → w921217 → w785506.w321121
  w386139 : w639336 → w737261 → w744221 → w785506.w321121 → w785506.v775441
  w214302 : w639336 → w519087
  w661326 : w639336 → w599392
  w849304 : w639336 → w617922 → w280273
  w236876 : w639336 → w280273 → w520513
  w617303 : w639336 → w976624
  w083538 : w639336 → w737261 → w744221 → w599392 → w520513 → w976624 → w361752
  w483826 : w639336 → w737261 → w744221 → w519087 → w361752 → w785506.v775441 → w785506.w523715

theorem w516783 (o : w639336) (q : w682810) (w189277 : w352521) (w551788 : w668506) : w557887 :=
  have w463754 := q.w906183 o
  have w104916 := q.w617421 o w463754
  have w488197 := q.w947356 o
  have w247425 := q.w190369 o
  have w857277 := q.w253090 o
  have w105126 := q.w056050 o
  have w113497 := q.dom o
  have w347254 := q.w025974 o w113497
  have w397886 := q.w514768 o
  have w339633 := q.w905253 o
  have w648233 := q.w959988 o w339633
  have w851272 := q.w872917 o w189277 w104916 w488197 w247425 w857277 w105126 w347254 w397886 w339633
  have w132051 := q.w174025 o w397886 w648233 w851272
  have w512967 := q.spec o
  have w022394 := q.drop o w512967
  have w458234 := q.descend o
  have w294803 := q.w265185 o w022394 w458234
  have w160995 := q.w354605 o w022394
  have w075797 := q.w736900 o w397886 w132051 w160995
  have w860276 := q.adapt o
  have w403774 := q.w404988 o w860276
  have w524526 := q.w386176 o w403774
  have w170893 := q.w636743 o
  have w189625 := q.w798475 o w397886 w512967 w022394 w458234 w294803 w075797 w524526 w551788 w170893
  w189625

theorem w846923 (o : w639336) (q : w682810) (w189625 : w557887) (w986800 : w138530) :
    w785506.w321121 ∧ w785506.v775441 ∧ w785506.w523715 :=
  have w463754 := q.w906183 o
  have w397886 := q.w514768 o
  have w950187 := q.w689634 o
  have w734785 := q.w181810 o
  have w729650 := q.w910845 o w950187 w734785
  have w227325 := q.w585889 o w950187 w729650
  have w499877 := q.w251863 o
  have w969709 := q.w002901 o
  have w054247 := q.w954202 o w950187 w499877 w969709
  have w910755 := q.w437493 o w397886 w189625 w986800 w950187 w227325 w054247
  have w778760 := q.w215430 o
  have w148302 := q.w671979 o w950187 w734785 w778760
  have w032424 := q.w408426 o w910755 w148302
  have w526172 := q.w386139 o w950187 w734785
  have w204789 := q.w214302 o
  have w756835 := q.w661326 o
  have w502802 := q.w849304 o w463754
  have w555211 := q.w236876 o w502802
  have w379331 := q.w617303 o
  have w738169 := q.w083538 o w950187 w734785 w756835 w555211 w379331
  have w779707 := q.w483826 o w950187 w734785 w204789 w738169
  ⟨w032424, w526172 w032424, w779707 (w526172 w032424)⟩

end w675311.B
