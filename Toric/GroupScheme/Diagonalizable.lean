/-
Copyright (c) 2025 Yaël Dillies, Michał Mrugała, Sophie Morel, Andrew Yang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies, Michał Mrugała, Sophie Morel, Andrew Yang
-/
module

public import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup
public import Mathlib.AlgebraicGeometry.Limits
public import Toric.GroupScheme.MonoidAlgebra
public import Toric.Mathlib.RingTheory.HopfAlgebra.Diagonalizable

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Bialgebra Opposite Limits
open scoped AddMonoidAlgebra MonObj

universe u

namespace AlgebraicGeometry.Scheme
section Diag
variable {S T : Scheme.{u}} {R : CommRingCat.{u}} {M N O G : Type u} [AddCommMonoid M]
  [AddCommMonoid N] [AddCommMonoid O] [AddCommGroup G]

variable (S) in
def diagMonFunctor : AddCommMonCatᵒᵖ ⥤ Mon (Over S) :=
  AddCommMonCat.equivalence.functor.op ⋙
    (commMonAlg (ULift.{u} ℤ)).op ⋙ bialgSpec ↧(ULift.{u} ℤ) ⋙
      (Over.pullback (specULiftZIsTerminal.from S)).mapMon

variable (S M) in
/-- The spectrum of a monoid algebra over an arbitrary base scheme `S`. -/
def Diag : Scheme.{u} :=
  pullback
    (Spec ↧(MonoidAlgebra (ULift.{u} ℤ) <| Multiplicative M) ↘ Spec ↧(ULift.{u} ℤ))
    (specULiftZIsTerminal.from S)

@[simps! -isSimp]
instance Diag.canonicallyOver : (Diag S M).CanonicallyOver S := by unfold Diag; infer_instance

set_option backward.isDefEq.respectTransparency false in
@[simps! -isSimp one_left mul_left]
instance Diag.monObjAsOver : MonObj (asOver (Diag S M) S) := by unfold Diag; infer_instance

set_option backward.isDefEq.respectTransparency false in
@[simps! -isSimp inv_left]
instance Diag.grpObjAsOver : GrpObj (asOver (Diag S G) S) := by unfold Diag; infer_instance

set_option backward.isDefEq.respectTransparency false in
instance Diag.isCommMonObj_asOver : IsCommMonObj (asOver (Diag S M) S) := by
  unfold Diag; infer_instance

@[simp] lemma diagMonFunctor_obj (M : AddCommMonCatᵒᵖ) :
    (diagMonFunctor S).obj M = .mk ((Diag S M.unop).asOver S) := rfl

variable (S) in
/-- A monoid hom `M → N` induces a monoid morphism `Diag S N ⟶ Diag S M`. -/
def Diag.map (f : M →+ N) : Diag S N ⟶ Diag S M :=
  pullback.map _ _ _ _
    (Spec.map <| CommRingCat.ofHom <| MonoidAlgebra.mapDomainRingHom _ f.toMultiplicative)
    (𝟙 S) (𝟙 _) (by simp [specOverSpec_over, ← Spec.map_comp, ← CommRingCat.ofHom_comp]) (by simp)

set_option backward.isDefEq.respectTransparency false in
attribute [local simp] Diag.map Diag.canonicallyOver_over in
instance Diag.isOver_map {f : M →+ N} : (Diag.map S f).IsOver S where

instance Diag.isMonHom_map {f : M →+ N} : IsMonHom <| (Diag.map S f).asOver S :=
  inferInstanceAs <| IsMonHom <| ((diagMonFunctor S).map <| .op <| AddCommMonCat.ofHom f).hom

set_option backward.isDefEq.respectTransparency false in
@[simp] lemma diagMonFunctor_map {M N : AddCommMonCatᵒᵖ} (f : M ⟶ N) :
    (diagMonFunctor S).map f = .mk ((Diag.map S f.unop.hom).asOver S) := rfl

variable (S M) in
@[simp] lemma Diag.map_id : Diag.map S (.id M) = 𝟙 (Diag S M) := by simp [Diag.map]; rfl

variable (S) in
@[simp] lemma Diag.map_comp (f : N →+ O) (g : M →+ N) :
    Diag.map S (f.comp g) = Diag.map S f ≫ Diag.map S g :=
  congr(($((diagMonFunctor S).map_comp (.op <| AddCommMonCat.ofHom f)
    (.op <| AddCommMonCat.ofHom g))).hom.left)

variable (S) in
/-- A monoid iso `M ≃ N` induces a monoid isomorphism `Diag S M ≅ Diag S N`. -/
@[simps]
def Diag.mapIso (f : M ≃+ N) : Diag S M ≅ Diag S N where
  hom := Diag.map S f.symm
  inv := Diag.map S f
  hom_inv_id := by simp [← Diag.map_comp]
  inv_hom_id := by simp [← Diag.map_comp]

variable (R M) in
/-- The isomorphism `Diag (Spec R) M ≅ Spec R[M]` as monoid schemes over `Spec R`. -/
def diagSpecIsoMon :
    (diagMonFunctor (Spec R)).obj (.op ↧M) ≅ (bialgSpec R).obj (.op ↧R[M]) :=
  letI f := (algebraMap ℤ R).comp (ULift.ringEquiv.{0, u} (R := ℤ)).toRingHom
  (specCommMonAlgPullback (CommRingCat.ofHom f) _ (specULiftZIsTerminal.hom_ext _ _)).app
      (.op ↧(Multiplicative M)) ≪≫
    (bialgSpec R).mapIso (CommBialgCat.isoMk <| AddMonoidAlgebra.toMultiplicativeBialgEquiv ..).op

variable (R M) in
def diagSpecIso : Diag (Spec R) M ≅ Spec ↧R[M] :=
  (Mon.forget _ ⋙ Over.forget _).mapIso (diagSpecIsoMon R M)

instance isOver_diagSpecIso_hom : (diagSpecIso R M).hom.IsOver (Spec R) where
  comp_over := Over.w (diagSpecIsoMon R M).hom.hom

instance isOver_diagSpecIso_inv : (diagSpecIso R M).inv.IsOver (Spec R) where
  comp_over := Over.w (diagSpecIsoMon R M).inv.hom

instance : IsMonHom ((diagSpecIso R M).hom.asOver (Spec R)) :=
  Mon.instIsMonHomHom (diagSpecIsoMon R M).hom

instance : IsMonHom ((diagSpecIso R M).inv.asOver (Spec R)) :=
  Mon.instIsMonHomHom (diagSpecIsoMon R M).inv

/-- `Diag` is invariant under pullback. -/
def diagPullbackIso (f : T ⟶ S) : pullback f (Diag S M ↘ S) ≅ Diag T M :=
  pullbackSymmetry _ _ ≪≫ pullbackLeftPullbackSndIso _ _ _ ≪≫
    pullback.congrHom (by simp) (by simp)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
lemma diagPullbackIso_hom_over (f : T ⟶ S) :
    (diagPullbackIso f).hom ≫ Diag T M ↘ T = pullback.fst _ _ := by
  simp [diagPullbackIso, Diag.canonicallyOver_over]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
lemma diagPullbackIso_inv_fst (f : T ⟶ S) :
    (diagPullbackIso f).inv ≫ pullback.fst _ _ = Diag T M ↘ T := by
  simp [diagPullbackIso, Diag.canonicallyOver_over]

set_option backward.isDefEq.respectTransparency false in
instance locallyOfFiniteType_diag [AddMonoid.FG M] : LocallyOfFiniteType (Diag S M ↘ S) := by
  apply MorphismProperty.pullback_snd
  simp only [specOverSpec_over, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType),
    CommRingCat.hom_ofHom, RingHom.finiteType_algebraMap]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
@[simp] lemma locallyOfFiniteType_diag_iff [hS : Nonempty S] :
    LocallyOfFiniteType (Diag S M ↘ S) ↔ AddMonoid.FG M where
  mpr _ := inferInstance
  mp h := by
    wlog hS : ∃ R, S = Spec R
    · obtain ⟨x⟩ := ‹Nonempty S›
      obtain ⟨i, x, rfl⟩ := S.affineCover.exists_eq x
      have that : Nonempty (S.affineCover.X i) := ⟨x⟩
      refine this (S := S.affineCover.X i) ?_ ⟨_, rfl⟩
      have : LocallyOfFiniteType (pullback.fst (S.affineCover.f i) (S.Diag M ↘ S)) :=
        MorphismProperty.pullback_fst _ _ ‹_›
      rw [← diagPullbackIso_inv_fst (S.affineCover.f i)]
      infer_instance
    obtain ⟨R, rfl⟩ := hS
    rw [Spec_carrier, PrimeSpectrum.nonempty_iff_nontrivial] at hS
    replace h : LocallyOfFiniteType (Spec ↧R[M] ↘ Spec R) := by
      rw [← MorphismProperty.cancel_left_of_respectsIso @LocallyOfFiniteType
        (diagSpecIso R M).hom]
      erw [comp_over]
      assumption
    simpa [specOverSpec_over, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType),
      RingHom.finiteType_algebraMap, AddMonoidAlgebra.finiteType_iff_fg] using h

variable (S) in
def diagFunctor : AddCommGrpCatᵒᵖ ⥤ Grp (Over S) :=
  commGroupAddCommGroupEquivalence.inverse.op ⋙
    (commGrpAlg (ULift.{u} ℤ)).op ⋙ hopfSpec ↧(ULift.{u} ℤ) ⋙
      (Over.pullback (specULiftZIsTerminal.from S)).mapGrp

@[simp] lemma diagFunctor_obj (M : AddCommGrpCatᵒᵖ) :
    (diagFunctor S).obj M = ⟨(Diag S M.unop).asOver S⟩ := rfl

set_option backward.isDefEq.respectTransparency false in
@[simp] lemma diagFunctor_map {M N : AddCommGrpCatᵒᵖ} (f : M ⟶ N) :
    (diagFunctor S).map f = Grp.homMk ((Diag.map S f.unop.hom).asOver S) := rfl

instance (M : AddCommMonCatᵒᵖ) : IsCommMonObj ((diagMonFunctor S).obj M).X :=
  inferInstanceAs (IsCommMonObj (asOver (Diag S M.unop) S))

instance (M : AddCommGrpCatᵒᵖ) : IsCommMonObj ((diagFunctor S).obj M).X :=
  inferInstanceAs (IsCommMonObj (asOver (Diag S M.unop) S))

@[simp]
lemma commHopfAlgCatEquivCogrpCommAlgCat_functor_map_ofHom_mul
    {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    [HopfAlgebra R S] [HopfAlgebra R T] [Coalgebra.IsCocomm R S] (f g : WithConv <| S →ₐc[R] T) :
    (commHopfAlgCatEquivCogrpCommAlgCat _).functor.map (CommHopfAlgCat.ofHom (f * g).ofConv) =
      (((commHopfAlgCatEquivCogrpCommAlgCat _).functor.map (CommHopfAlgCat.ofHom f.ofConv)).unop *
      ((commHopfAlgCatEquivCogrpCommAlgCat _).functor.map (CommHopfAlgCat.ofHom g.ofConv)).unop).op
        := by
  apply Quiver.Hom.unop_inj
  ext1
  apply Quiver.Hom.unop_inj
  ext1
  convert_to! (f * g).ofConv.toAlgHom =
    (Algebra.TensorProduct.lift f.ofConv g.ofConv
      (fun _ _ ↦ .all _ _)).comp (Bialgebra.comulAlgHom _ _)
  dsimp [BialgHom.convMul_def]
  rw [← AlgHom.comp_assoc]
  congr 1
  ext <;> simp

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma diagFunctor_map_add {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    (f g : M →+ N) :
    (diagFunctor S).map (AddCommGrpCat.ofHom (f + g)).op =
      (diagFunctor S).map (AddCommGrpCat.ofHom f).op *
        (diagFunctor S).map (AddCommGrpCat.ofHom g).op := by
  simp [diagFunctor, Functor.map_mul]

variable (R) in
def diagMonFunctorIso :
    diagMonFunctor (Spec R) ≅ AddCommMonCat.equivalence.functor.op ⋙
      (commMonAlg R).op ⋙ bialgSpec R :=
  letI f := (algebraMap ℤ R).comp (ULift.ringEquiv.{0, u} (R := ℤ)).toRingHom
  AddCommMonCat.equivalence.functor.op.isoWhiskerLeft <|
    specCommMonAlgPullback (CommRingCat.ofHom f) (specULiftZIsTerminal.from _)
      (specULiftZIsTerminal.hom_ext _ _)

lemma diagMonFunctorIso_app (M : AddCommMonCatᵒᵖ) :
    ((diagMonFunctorIso R).app M).hom.hom.left ≫
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.toMultiplicative R M.unop).toRingHom) =
      (diagSpecIso R M.unop).hom := rfl

variable (R) in
def diagFunctorIso :
    diagFunctor (Spec R) ≅ commGroupAddCommGroupEquivalence.inverse.op ⋙
      (commGrpAlg R).op ⋙ hopfSpec R :=
  letI f := (algebraMap ℤ R).comp (ULift.ringEquiv.{0, u} (R := ℤ)).toRingHom
  commGroupAddCommGroupEquivalence.inverse.op.isoWhiskerLeft <|
    specCommGrpAlgPullback (CommRingCat.ofHom f) (specULiftZIsTerminal.from _)
      (specULiftZIsTerminal.hom_ext _ _)

lemma diagFunctorIso_app (M : AddCommGrpCatᵒᵖ) :
    ((diagFunctorIso R).app M).hom.hom.hom.left ≫
      Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.toMultiplicative R M.unop).toRingHom) =
      (diagSpecIso R M.unop).hom := rfl

instance faithful_diagFunctor {R : Type*} [CommRing R] [Nontrivial R] :
    (diagFunctor <| Spec ↧R).Faithful :=
  have : (hopfSpec ↧R).Faithful := hopfSpec.instFaithful
  .of_iso (diagFunctorIso ↧R).symm

instance full_diagFunctor {R : Type*} [CommRing R] [IsDomain R] :
   (diagFunctor <| Spec ↧R).Full :=
  have : (hopfSpec ↧R).Full := hopfSpec.instFull
  .of_iso (diagFunctorIso ↧R).symm

section

variable {G G' G'' H H' S : Scheme.{u}} [G.Over S] [G'.Over S] [G''.Over S] [H.Over S] [H'.Over S]
  [GrpObj (G.asOver S)] [GrpObj (G'.asOver S)] [GrpObj (G''.asOver S)]
  [GrpObj (H.asOver S)] [GrpObj (H'.asOver S)]

variable (G G' S) in
def HomGrp : Type u := Additive (Grp.mk (G.asOver S) ⟶ .mk (G'.asOver S))

instance [IsCommMonObj (G'.asOver S)] : AddCommGroup (HomGrp G G' S) := by
  delta HomGrp; infer_instance

def HomGrp.ofHom (f : G ⟶ G') [f.IsOver S] [IsMonHom (f.asOver S)] : HomGrp G G' S :=
  Additive.ofMul (Grp.homMk (f.asOver S))

def HomGrp.hom (f : HomGrp G G' S) : G ⟶ G' := f.toMul.hom.hom.left

@[simp]
lemma HomGrp.hom_ofHom (f : G ⟶ G') [f.IsOver S] [IsMonHom (f.asOver S)] :
  hom (ofHom (S := S) f) = f := rfl

@[ext]
lemma HomGrp.toHom_injective : Function.Injective (HomGrp.hom (G := G) (G' := G') (S := S)) := by
  intros _ _ H; delta HomGrp; ext; exact H

def HomGrp.comp (f : HomGrp G G' S) (g : HomGrp G' G'' S) : HomGrp G G'' S :=
  .ofMul (f.toMul ≫ g.toMul)

@[simp]
lemma HomGrp.hom_comp (f : HomGrp G G' S) (g : HomGrp G' G'' S) :
    (f.comp g).hom = f.hom ≫ g.hom := rfl

lemma HomGrp.comp_add [IsCommMonObj (G'.asOver S)] [IsCommMonObj (G''.asOver S)]
    (f f' : HomGrp G G' S) (g : HomGrp G' G'' S) :
    (f + f').comp g = f.comp g + f'.comp g := by
  apply Additive.toMul.injective
  dsimp [HomGrp.comp, HomGrp]
  exact MonObj.mul_comp f.toMul f'.toMul g.toMul

@[simp]
lemma HomGrp.comp_zero [IsCommMonObj (G''.asOver S)] (f : HomGrp G G' S) :
    f.comp (0 : HomGrp G' G'' S) = 0 := by
  apply Additive.toMul.injective
  dsimp [HomGrp.comp, HomGrp]
  exact MonObj.comp_one _

@[simp]
lemma HomGrp.zero_comp [IsCommMonObj (G'.asOver S)] [IsCommMonObj (G''.asOver S)]
    (f : HomGrp G' G'' S) : (0 : HomGrp G G' S).comp f = 0 := by
  apply Additive.toMul.injective
  dsimp [HomGrp.comp, HomGrp]
  exact MonObj.one_comp f.toMul

lemma HomGrp.add_comp [IsCommMonObj (G''.asOver S)] (f : HomGrp G G' S) (g g' : HomGrp G' G'' S) :
    f.comp (g + g') = f.comp g + f.comp g' := by
  apply Additive.toMul.injective
  dsimp [HomGrp.comp, HomGrp]
  exact MonObj.comp_mul _ _ _

instance {X Y S : Scheme} [X.Over S] [Y.Over S] (e : X ≅ Y) [e.hom.IsOver S] : e.inv.IsOver S where
  comp_over := by rw [Iso.inv_comp_eq, comp_over]

set_option backward.defeqAttrib.useBackward true in
instance {X Y S : Scheme} [X.Over S] [Y.Over S] [MonObj (X.asOver S)] [MonObj (Y.asOver S)]
    (e : X ≅ Y) [e.hom.IsOver S] [IsMonHom (e.hom.asOver S)] : IsMonHom (e.inv.asOver S) := by
  let e' : X.asOver S ≅ Y.asOver S := Over.isoMk e (by simp)
  have : IsMonHom e'.hom := ‹_›
  exact inferInstanceAs (IsMonHom e'.inv)

instance {X Y S : Scheme} [X.Over S] [Y.Over S] (e : X ≅ Y) [e.hom.IsOver S] :
    e.symm.hom.IsOver S where

instance {X Y S : Scheme} [X.Over S] [Y.Over S] [MonObj (X.asOver S)] [MonObj (Y.asOver S)]
    (e : X ≅ Y) [e.hom.IsOver S] [IsMonHom (e.hom.asOver S)] :
  IsMonHom (e.symm.hom.asOver S) where

instance {X S : Scheme.{u}} [X.Over S] : (Iso.refl X).hom.IsOver S where

instance {X S : Scheme.{u}} [X.Over S] [MonObj (X.asOver S)] :
    IsMonHom ((Iso.refl X).hom.asOver S) where

def HomGrp.congr (e₁ : G ≅ G') (e₂ : H ≅ H')
    [IsCommMonObj (H.asOver S)] [IsCommMonObj (H'.asOver S)]
    [e₁.hom.IsOver S] [IsMonHom (e₁.hom.asOver S)]
    [e₂.hom.IsOver S] [IsMonHom (e₂.hom.asOver S)] :
    HomGrp G H S ≃+ HomGrp G' H' S where
  toFun f := .comp (.comp (.ofHom e₁.inv) f) (.ofHom e₂.hom)
  invFun f := .comp (.comp (.ofHom e₁.hom) f) (.ofHom e₂.inv)
  left_inv f := by ext; simp
  right_inv f := by ext; simp
  map_add' f g := by simp [add_comp, comp_add]

end

variable (S) in
def diagHomGrp {M N : Type u} [AddCommGroup M] [AddCommGroup N] (f : M →+ N) :
    HomGrp (Diag S N) (Diag S M) S := .ofMul <| by
  have := (diagFunctor S).map (AddCommGrpCat.ofHom f).op
  dsimp at this
  exact this

lemma diagHomGrp_comp {M N O : Type u} [AddCommGroup M] [AddCommGroup N] [AddCommGroup O]
    (f : M →+ N) (g : N →+ O) :
    (diagHomGrp S g).comp (diagHomGrp S f) = diagHomGrp S (g.comp f) := by
  simpa [HomGrp, diagHomGrp, HomGrp.comp]
    using (S.diagFunctor.map_comp (AddCommGrpCat.ofHom g).op (AddCommGrpCat.ofHom f).op).symm

set_option backward.isDefEq.respectTransparency false in
lemma diagHomGrp_add {M N : Type u} [AddCommGroup M] [AddCommGroup N] (f g : M →+ N) :
    diagHomGrp S (f + g) = diagHomGrp S f + diagHomGrp S g := by
  simpa [diagHomGrp] using congr(Additive.ofMul $(diagFunctor_map_add (S := S) f g))

set_option backward.isDefEq.respectTransparency false in
def diagHomEquiv {R M N : Type u} [CommRing R] [IsDomain R] [AddCommGroup M] [AddCommGroup N] :
    (N →+ M) ≃+ HomGrp (Diag (Spec ↧R) M) (Diag (Spec ↧R) N) (Spec ↧R) :=
  letI e := Functor.FullyFaithful.homEquiv (.ofFullyFaithful <| diagFunctor <| Spec ↧R)
    (X := .op ↧M) (Y := .op ↧N)
  { toFun f := Additive.ofMul <| by have := e (AddCommGrpCat.ofHom f).op; dsimp at this; exact this
    invFun f := (e.symm <| by dsimp; exact f.toMul).unop.hom
    left_inv _ := by dsimp at *; erw [e.symm_apply_apply]; rfl
    right_inv _ := by dsimp at *; erw [e.apply_symm_apply]; rfl
    map_add' := diagHomGrp_add  }

lemma diagHomEquiv_apply {R M N : Type u}
    [CommRing R] [IsDomain R] [AddCommGroup M] [AddCommGroup N] (f : N →+ M) :
    diagHomEquiv (R := R) f = diagHomGrp (Spec _) f := rfl

end Diag

section Scheme
variable {S G H : Scheme.{u}} [G.Over S] [H.Over S] [GrpObj (asOver G S)]
  [GrpObj (asOver H S)]

variable (S G) in
@[mk_iff]
class IsDiagonalizable : Prop where
  existsIso :
    ∃ (A : Type u) (_ : AddCommGroup A) (e : G ≅ Diag S A) (_ : e.hom.IsOver S),
      IsMonHom <| e.hom.asOver S

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
instance {A : Type u} [AddCommGroup A] : IsDiagonalizable S (Diag S A) :=
  ⟨A, ‹_›, by exact .refl _, by dsimp; infer_instance, by dsimp; infer_instance⟩

set_option backward.defeqAttrib.useBackward true in
lemma IsDiagonalizable.of_iso [IsDiagonalizable S H]
    (e : G ≅ H) [e.hom.IsOver S] [IsMonHom <| e.hom.asOver S] : IsDiagonalizable S G :=
  let ⟨A, _, e', _, _⟩ := ‹IsDiagonalizable S H›
  ⟨A, _, e.trans e', by dsimp; infer_instance, by dsimp; infer_instance⟩

lemma IsDiagonalizable.of_isIso [IsDiagonalizable S H]
    (f : G ⟶ H) [IsIso f] [f.IsOver S] [IsMonHom (f.asOver S)] : IsDiagonalizable S G :=
  have : IsMonHom (Hom.asOver (asIso f).hom S) := ‹_›
  .of_iso (asIso f)

end Scheme

section CommRing
variable {R : CommRingCat.{u}} {G : Scheme.{u}} [G.Over (Spec R)] [GrpObj (asOver G (Spec R))]
  {A : Type u} [AddCommGroup A]

set_option backward.isDefEq.respectTransparency false in
instance : IsDiagonalizable (Spec R) (Spec ↧R[A]) := .of_isIso (diagSpecIso R A).inv

set_option backward.isDefEq.respectTransparency false in
/-- The spectrum of a diagonalisable Hopf algebra is a diagonalisable group scheme. -/
instance isDiagonalizable_spec {H : Type u} [CommRing H] [HopfAlgebra R H]
    [HopfAlgebra.IsDiagonalizable R H] : IsDiagonalizable (Spec R) (Spec ↧H) := by
  obtain ⟨G, _, ⟨e⟩⟩ := HopfAlgebra.IsDiagonalizable.exists_commGroup (R := R) (A := H)
  let e' : R[Additive G] ≃ₐc[R] H :=
    (AddMonoidAlgebra.toMultiplicativeBialgEquiv R R (Additive G)).trans e.symm
  let f : Spec ↧H ≅ Spec ↧R[Additive G] :=
    Scheme.Spec.mapIso e'.toAlgEquiv.toRingEquiv.toCommRingCatIso.op
  have : f.hom.IsOver (Spec R) := by
    change ((bialgSpec R).map <| .op <| CommBialgCat.ofHom e'.toBialgHom).hom.left.IsOver _
    infer_instance
  have hf : f.hom.asOver (Spec R) =
      ((bialgSpec R).map <| .op <| CommBialgCat.ofHom e'.toBialgHom).hom := rfl
  have : IsMonHom (f.hom.asOver (Spec R)) := by rw [hf]; infer_instance
  exact .of_iso f

set_option backward.isDefEq.respectTransparency false in
attribute [local simp] MonObj.ofIso_one MonObj.ofIso_mul in
instance isMonHom_isoSpec_hom [IsAffine G] : IsMonHom (G.isoSpec.hom.asOver (Spec R)) := by
  have hhom : (G.isoSpec.asOver (Spec R)).hom = G.isoSpec.hom.asOver (Spec R) := rfl
  rw [← hhom]
  let : MonObj ((algSpec R).obj <| .op ↧Γ(G, ⊤)) := .ofIso <| G.isoSpec.asOver (Spec R)
  let : MonObj (op <| CommAlgCat.of R Γ(G, ⊤)) := algSpec.fullyFaithful.monObj _
  have h1 : η[(Spec Γ(G, ⊤)).asOver (Spec R)] =
      Functor.LaxMonoidal.ε (algSpec R) ≫ (algSpec R).map η[op <| CommAlgCat.of R Γ(G, ⊤)] := rfl
  have h2 : μ[(Spec Γ(G, ⊤)).asOver (Spec R)] =
      Functor.LaxMonoidal.μ (algSpec R) _ _ ≫
        (algSpec R).map μ[op <| CommAlgCat.of R Γ(G, ⊤)] := rfl
  constructor
  · change η[G.asOver (Spec R)] ≫ (G.isoSpec.asOver (Spec R)).hom =
      η[(Spec Γ(G, ⊤)).asOver (Spec R)]
    rw [h1]
    simp
  · change μ[G.asOver (Spec R)] ≫ (G.isoSpec.asOver (Spec R)).hom =
      MonoidalCategory.tensorHom (G.isoSpec.asOver (Spec R)).hom (G.isoSpec.asOver (Spec R)).hom ≫
        μ[(Spec Γ(G, ⊤)).asOver (Spec R)]
    rw [h2]
    have hhi : G.isoSpec.hom.asOver (Spec R) ≫ G.isoSpec.inv.asOver (Spec R) = 𝟙 _ :=
      (G.isoSpec.asOver (Spec R)).hom_inv_id
    simp [hhi]

set_option backward.isDefEq.respectTransparency false in
/-- An affine group scheme `G` over `Spec R` is diagonalizable iff its Hopf algebra of global
sections `Γ(G, ⊤)` is a diagonalizable `R`-Hopf algebra. -/
lemma isDiagonalizable_iff_hopfAlgebra [IsAffine G] :
    IsDiagonalizable (Spec R) G ↔ HopfAlgebra.IsDiagonalizable R Γ(G, ⊤) where
  mp h := by
    obtain ⟨A, _, e, _, _⟩ := h
    let eG : Spec ↧Γ(G, ⊤) ≅ Spec ↧R[A] := G.isoSpec.symm ≪≫ e ≪≫ diagSpecIso R A
    have : eG.hom.IsOver (Spec R) := by dsimp [eG]; infer_instance
    have : IsMonHom (eG.hom.asOver (Spec R)) := by dsimp [eG]; infer_instance
    have : IsMonHom (eG.asOver (Spec R)).hom := ‹_›
    have : IsMonHom (eG.inv.asOver (Spec R)) := inferInstanceAs (IsMonHom (eG.asOver (Spec R)).inv)
    let eMon : (bialgSpec R).obj (.op <| CommBialgCat.of R Γ(G, ⊤)) ≅
        (bialgSpec R).obj (.op <| CommBialgCat.of R R[A]) :=
      { hom := Mon.Hom.mk (eG.hom.asOver (Spec R))
        inv := Mon.Hom.mk (eG.inv.asOver (Spec R))
        hom_inv_id := by ext : 2; exact eG.hom_inv_id
        inv_hom_id := by ext : 2; exact eG.inv_hom_id }
    let eBialg : CommBialgCat.of R R[A] ≅ CommBialgCat.of R Γ(G, ⊤) :=
      (bialgSpec.fullyFaithful.preimageIso eMon).unop
    let eEquiv : R[A] ≃ₐc[R] Γ(G, ⊤) :=
      BialgEquiv.ofBialgHom eBialg.hom.hom eBialg.inv.hom
        (BialgHom.ext fun x ↦ congr($(eBialg.inv_hom_id) x))
        (BialgHom.ext fun x ↦ congr($(eBialg.hom_inv_id) x))
    exact .of_bialgEquiv eEquiv
  mpr _ := by
    have : IsDiagonalizable (Spec R) (Spec Γ(G, ⊤)) := isDiagonalizable_spec (H := Γ(G, ⊤))
    exact .of_iso G.isoSpec

variable [IsDomain R]

set_option backward.isDefEq.respectTransparency false in
/-- An affine algebraic group `G` over a domain `R` is diagonalizable iff `Γ(G, ⊤)` is torsion-free
over `R` and `R`-spanned by its group-like elements. -/
lemma isDiagonalizable_iff_noZeroSMulDivisors_and_span_isGroupLikeElem_eq_top [IsAffine G] :
    IsDiagonalizable (Spec R) G ↔
      NoZeroSMulDivisors R Γ(G, ⊤) ∧
        Submodule.span R {a : Γ(G, ⊤) | IsGroupLikeElem R a} = ⊤ where
  mp h := by
    have : HopfAlgebra.IsDiagonalizable R Γ(G, ⊤) := isDiagonalizable_iff_hopfAlgebra.mp h
    obtain ⟨M, _, ⟨e⟩⟩ := HopfAlgebra.IsDiagonalizable.exists_iso R Γ(G, ⊤)
    have : NoZeroSMulDivisors R (MonoidAlgebra R M) :=
      ⟨fun {r x} hrx ↦ or_iff_not_imp_left.2 fun hr ↦
        MonoidAlgebra.ext <| Finsupp.ext fun m ↦ by
          have hm : r * MonoidAlgebra.coeff x m = 0 := by
            simpa [MonoidAlgebra.coeff_smul] using congr(MonoidAlgebra.coeff $hrx m)
          exact (mul_eq_zero.1 hm).resolve_left hr⟩
    refine ⟨?_, HopfAlgebra.span_isGroupLikeElem_eq_top_of_isDiagonalizable⟩
    exact e.toLinearEquiv.injective.noZeroSMulDivisors e.toLinearEquiv (map_zero _) (map_smul _)
  mpr := fun ⟨_, hspan⟩ ↦
    isDiagonalizable_iff_hopfAlgebra.mpr (.of_span_isGroupLikeElem_eq_top hspan)

set_option backward.isDefEq.respectTransparency false in
/-- An affine algebraic group `G` over a domain `R` whose coordinate ring `Γ(G, ⊤)` is torsion-free
over `R` (automatic when `R` is a field or `G` is flat over `Spec R`) is diagonalizable iff `Γ(G)`
is `R`-spanned by its group-like elements.

Without `NoZeroSMulDivisors R Γ(G, ⊤)` the converse fails over a general domain (for example,
`G = Spec (ℤ[x] / (2x, x^2))` over `Spec ℤ` with `Δ(1 + x) = (1 + x) ⊗ (1 + x)`, `ε(x) = 0`,
`S = id` is spanned by its group-like elements `1` and `1 + x` but has `2`-torsion, so it cannot be
isomorphic to `Spec ℤ[M]` for any abelian group `M`).

Note that this is more generally true over arbitrary commutative rings with connected spectrum when
`G` is flat, see SGA III, Exposé VIII for more info.

Note that more generally a not necessarily affine algebraic group `G` over a field `K` is
diagonalizable iff it is affine and `Γ(G)` is `K`-spanned by its group-like elements, but we do not
prove that. -/
lemma isDiagonalizable_iff_span_isGroupLikeElem_eq_top [IsAffine G]
    [NoZeroSMulDivisors R Γ(G, ⊤)] :
    IsDiagonalizable (Spec R) G ↔ Submodule.span R {a : Γ(G, ⊤) | IsGroupLikeElem R a} = ⊤ := by
  rw [isDiagonalizable_iff_hopfAlgebra,
    HopfAlgebra.isDiagonalizable_iff_span_isGroupLikeElem_eq_top]

end CommRing
end AlgebraicGeometry.Scheme
