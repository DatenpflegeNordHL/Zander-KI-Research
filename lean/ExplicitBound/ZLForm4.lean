/-
Copyright 2026 Dustin Zander.
Released under the Apache License 2.0 as described in the file LICENSE.
-/
import ExplicitBound.ZLKlein

open Finset
namespace ZL.Acht
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def frei3 : G := ∅
def rep3 : List G := [∅]

def neu4 : List X := [
  {0,1}, {0,2}, {0,3}, {1,2}, {1,3}, {2,3}]
def frei4 := frei3 ∪ neu4.toFinset
def rep4 : List G := [
  ∅, {{0,1}},
  {{0,1},{0,2}}, {{0,1},{0,2},{0,3}},
  {{0,1},{0,2},{1,2}}, {{0,3},{1,2}},
  {{0,1},{0,3},{1,2}}, {{0,1},{0,2},{0,3},{1,2}},
  {{0,2},{0,3},{1,2},{1,3}}, {{0,1},{0,2},{0,3},{1,2},{1,3}},
  {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}}]

def zug4_0 : List Zug := [
  ⟨0,16434824,false⟩, ⟨1,16433690,false⟩, ⟨1,16434201,false⟩, ⟨2,16433291,false⟩, ⟨1,16434705,false⟩,
  ⟨2,16433354,false⟩, ⟨2,16433361,false⟩, ⟨4,16433361,false⟩, ⟨1,16434264,false⟩, ⟨2,16433795,false⟩,
  ⟨2,16434243,false⟩, ⟨3,16434243,false⟩, ⟨5,16434824,false⟩, ⟨6,16433690,false⟩, ⟨6,16434201,false⟩,
  ⟨7,16433291,false⟩, ⟨1,16434768,false⟩, ⟨2,16433858,false⟩, ⟨5,16434376,false⟩, ⟨6,16433242,false⟩,
  ⟨2,16434754,false⟩, ⟨3,16434754,false⟩, ⟨6,16434705,false⟩, ⟨7,16433354,false⟩, ⟨2,16433872,false⟩,
  ⟨4,16433872,false⟩, ⟨6,16434264,false⟩, ⟨7,16433795,false⟩, ⟨6,16434768,false⟩, ⟨7,16433858,false⟩,
  ⟨8,16434824,false⟩, ⟨9,16433690,false⟩, ⟨1,16434824,false⟩, ⟨5,16433872,false⟩, ⟨2,16434369,false⟩,
  ⟨6,16433305,false⟩, ⟨2,16434817,false⟩, ⟨6,16433361,false⟩, ⟨3,16434817,false⟩, ⟨7,16433361,false⟩,
  ⟨2,16434376,false⟩, ⟨6,16433816,false⟩, ⟨4,16434376,false⟩, ⟨7,16434243,false⟩, ⟨6,16434824,false⟩,
  ⟨8,16434768,false⟩, ⟨7,16434369,false⟩, ⟨9,16434201,false⟩, ⟨2,16434824,false⟩, ⟨6,16433872,false⟩,
  ⟨6,16434376,false⟩, ⟨8,16434264,false⟩, ⟨4,16434824,false⟩, ⟨7,16434754,false⟩, ⟨7,16434817,false⟩,
  ⟨9,16434705,false⟩, ⟨3,16434824,false⟩, ⟨7,16433872,false⟩, ⟨7,16434376,false⟩, ⟨9,16434264,false⟩,
  ⟨7,16434824,false⟩, ⟨9,16434768,false⟩, ⟨9,16434824,false⟩, ⟨10,16434824,false⟩]

def zug4 := zug4_0

theorem form4 : neu4.toFinset ⊆ innen.powersetCard 2 ∧
    synchron (Zug.ok frei4 rep4) (erweitert rep3 neu4) zug4 = true := by
  decide +kernel

end ZL.Acht
